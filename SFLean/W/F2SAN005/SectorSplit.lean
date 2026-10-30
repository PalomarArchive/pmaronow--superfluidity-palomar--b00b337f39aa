module

public import SFLean.W.F2SAN005.GeometryEvents
public import SFLean.W.F2SAN005.PiIntegration
public import SFLean.W.F2SAN005.Conversion

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths (R3 Time)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND

theorem option_prod {M : Type*} [CommMonoid M] (P : PathJob)
    (σ : Assignment P.q.N (P.nstar + 1)) (f : Fin P.q.N → Fin (P.nstar + 1) → M) :
    (∏ i, match σ i with | none => 1 | some n => f i n) =
      ∏ i : {i : Fin P.q.N // σ i ≠ none}, f i (markColor P σ i) := by
  let a (i : Fin P.q.N) : M := match σ i with | none => 1 | some n => f i n
  have h := Fintype.prod_subtype_mul_prod_subtype (fun i => σ i = none) a
  have h₀ : (∏ i : {i : Fin P.q.N // σ i = none}, a i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp only [a, i.property]
  rw [h₀, one_mul] at h
  change (∏ i, a i) = _
  rw [← h]
  apply Finset.prod_congr rfl
  intro i _
  simp only [a, some_markColor P σ i i.property]

theorem assignmentWeight_marked (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (w : Path P.q.N) :
    assignmentWeight P σ w = ∏ i : {i : Fin P.q.N // σ i ≠ none},
      binWeight P (markColor P σ i) (particle w i) := option_prod P σ _

theorem colorSurvival_split (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (w : Fin P.q.N → Path 1) :
    (∀ u : Time, (fun i => canonical P.q.geometry (w i u 0)) ∈ colorAllowed P.geometry σ) ↔
      (fun i : {i : Fin P.q.N // σ i = none} => w i) ∈ unmarkedSurvival P σ ∧
        ∀ i : {i : Fin P.q.N // σ i ≠ none}, w i ∈ markedSurvival P (markColor P σ i) := by
  simp only [colorAllowed_canonical]
  constructor
  · intro h
    constructor
    · intro t
      refine ⟨fun i => (h t).1 i i.property, ?_⟩
      intro i j hij
      exact (h t).2.1 i j (fun heq => hij (Subtype.ext heq)) i.property j.property
    · intro i t
      exact (h t).2.2 i (markColor P σ i) (some_markColor P σ i i.property)
  · rintro ⟨ho, hm⟩ t
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact (ho t).1 ⟨i, hi⟩
    · intro i j hij hi hj
      exact (ho t).2 ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => hij (congrArg Subtype.val heq))
    · intro i n hi
      have hne : σ i ≠ none := by rw [hi]; simp
      simpa only [markColor, hi, Option.getD_some, PathJob.geometry, markedSurvival] using hm ⟨i, hne⟩ t

theorem measurable_colorSurvival (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) :
    MeasurableSet {w : Fin P.q.N → Path 1 |
      ∀ u : Time, (fun i => canonical P.q.geometry (w i u 0)) ∈ colorAllowed P.geometry σ} := by
  have heq : {w : Fin P.q.N → Path 1 |
      ∀ u : Time, (fun i => canonical P.q.geometry (w i u 0)) ∈ colorAllowed P.geometry σ} =
      {w | (fun i : {i : Fin P.q.N // σ i = none} => w i) ∈ unmarkedSurvival P σ} ∩
        ⋂ i : {i : Fin P.q.N // σ i ≠ none}, {w | w i ∈ markedSurvival P (markColor P σ i)} := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, colorSurvival_split]
  rw [heq]
  exact ((unmarkedSurvival_open P hP σ).measurableSet.preimage
    (show Measurable (fun w : Fin P.q.N → Path 1 =>
      fun i : {i : Fin P.q.N // σ i = none} => w i.val) from
        Measurable.of_eval (fun i => measurable_pi_apply i.val))).inter
      (MeasurableSet.iInter (fun i => (markedSurvival_open P (markColor P σ i.val)).measurableSet.preimage
        (measurable_pi_apply i.val)))

theorem sectorBridgeMass_integral (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N) :
    sectorBridgeMass P σ x y =
      ∫⁻ w, (unmarkedSurvival P σ).indicator (fun _ => (1 : ℝ≥0∞)) (fun i => w i) *
        ∏ i : {i : Fin P.q.N // σ i ≠ none},
          (markedSurvival P (markColor P σ i)).indicator (fun _ => (1 : ℝ≥0∞)) (w i)
        ∂Measure.pi (fun i : Fin P.q.N => freeBridge P.q.geometry 1
          (kineticCoefficient 3 σ i * delta P.q) (fun _ => x i) (fun _ => y i)) := by
  have hi := lintegral_indicator (μ := Measure.pi (fun i : Fin P.q.N => freeBridge P.q.geometry 1
    (kineticCoefficient 3 σ i * delta P.q) (fun _ => x i) (fun _ => y i)))
      (measurable_colorSurvival P hP σ) (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at hi
  rw [sectorBridgeMass, ← hi]
  apply lintegral_congr
  intro w
  simp only [indicator_apply, mem_ofPred_eq, colorSurvival_split, Fintype.prod_boole]
  by_cases ho : (fun i : {i : Fin P.q.N // σ i = none} => w i) ∈ unmarkedSurvival P σ <;>
    simp only [ho, ite_true, ite_false, true_and, false_and, one_mul, zero_mul]

theorem survival_open (P : PathJob) (hP : P.Valid) :
    IsOpen (survival P.q.geometry P.q.N (radius P.q)) := by
  simpa only [range_subset_iff, survival, allowed, originalAllowed, PathJob.geometry] using
    ContinuousMap.isOpen_setOfPred_range_subset (originalAllowed_open P hP)

theorem surviving_unmarked (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (w : Path P.q.N) (hw : w ∈ survival P.q.geometry P.q.N (radius P.q)) :
    (fun i : {i : Fin P.q.N // σ i = none} => splitPaths P.q.N w i) ∈ unmarkedSurvival P σ := by
  intro t
  refine ⟨fun i => (hw t).1 i, ?_⟩
  intro i j hij
  exact (hw t).2 i j (fun heq => hij (Subtype.ext heq))

theorem assignment_integral_drop (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N) :
    (∫⁻ w in survival P.q.geometry P.q.N (radius P.q), assignmentWeight P σ w
      ∂freeBridge P.q.geometry P.q.N (delta P.q) x y) ≤
      ∫⁻ w, (unmarkedSurvival P σ).indicator (fun _ => (1 : ℝ≥0∞)) (fun i => w i) *
        ∏ i : {i : Fin P.q.N // σ i ≠ none}, binWeight P (markColor P σ i) (particle (w i) 0)
        ∂Measure.pi (fun i : Fin P.q.N =>
          freeBridge P.q.geometry 1 (delta P.q) (fun _ => x i) (fun _ => y i)) := by
  let F (w : Fin P.q.N → Path 1) : ℝ≥0∞ :=
    (unmarkedSurvival P σ).indicator (fun _ => 1) (fun i => w i) *
      ∏ i : {i : Fin P.q.N // σ i ≠ none}, binWeight P (markColor P σ i) (particle (w i) 0)
  have hF : Measurable F := by
    apply Measurable.mul
    · exact (measurable_const.indicator (unmarkedSurvival_open P hP σ).measurableSet).comp
        (show Measurable (fun w : Fin P.q.N → Path 1 =>
          fun i : {i : Fin P.q.N // σ i = none} => w i.val) from
            Measurable.of_eval (fun i => measurable_pi_apply i.val))
    · exact Finset.measurable_prod _ (fun i _ =>
        ((measurable_binWeight P (markColor P σ i.val)).comp
          (continuous_particle 1 0).measurable).comp (measurable_pi_apply i.val))
  change _ ≤ ∫⁻ w, F w ∂Measure.pi _
  rw [← split_freeBridge P.q.geometry P.q.N (delta P.q) x y,
    lintegral_map hF (continuous_splitPaths P.q.N).measurable]
  calc
    _ ≤ ∫⁻ w in survival P.q.geometry P.q.N (radius P.q), F (splitPaths P.q.N w)
        ∂freeBridge P.q.geometry P.q.N (delta P.q) x y := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (survival_open P hP).measurableSet] with w hw
      change assignmentWeight P σ w ≤
        (unmarkedSurvival P σ).indicator (fun _ => (1 : ℝ≥0∞))
          (fun i => splitPaths P.q.N w i) * _
      rw [indicator_of_mem (surviving_unmarked P σ w hw), one_mul, assignmentWeight_marked]
      rfl
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end SFLean.Full.W.F2SAN005
