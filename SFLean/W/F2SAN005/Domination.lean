module

public import SFLean.W.F2SAN005.SectorSplit

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND

def markedCoefficient (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) : ℝ≥0∞ :=
  ∏ i : {i : Fin P.q.N // σ i ≠ none},
    ENNReal.ofReal (ell P.constants P.q P.event P.lam (markColor P σ i) *
      P.geometry.cutoff (markColor P σ i) (x i) * P.geometry.cutoff (markColor P σ i) (y i))

theorem coefficient_sector_eq (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N) :
    markedCoefficient P σ x y * sectorBridgeMass P σ x y =
      ENNReal.ofReal (colorAmplitude P.geometry σ x * colorAmplitude P.geometry σ y) *
        P.sectorENN (delta P.q) σ x y := by
  have hn (i : {i : Fin P.q.N // σ i ≠ none}) :
      0 ≤ ell P.constants P.q P.event P.lam (markColor P σ i) *
        P.geometry.cutoff (markColor P σ i) (x i) * P.geometry.cutoff (markColor P σ i) (y i) :=
    mul_nonneg (mul_nonneg (ell_nonneg P hP _) (cutoff_nonneg _ _ _ _)) (cutoff_nonneg _ _ _ _)
  rw [markedCoefficient, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i)]
  rw [← option_prod P σ (fun i n => ell P.constants P.q P.event P.lam n *
    P.geometry.cutoff n (x i) * P.geometry.cutoff n (y i))]
  erw [← amplitude_gap_cancellation P hP σ x y]
  rw [ENNReal.ofReal_mul (mul_nonneg (colorAmplitude_nonneg P σ x) (colorAmplitude_nonneg P σ y)),
    PathJob.sectorENN, mul_assoc]
  rfl

theorem amplitude_nonzero_mem (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (x : Configuration R3 P.q.N) (hx : x ∈ originalAllowed P.geometry)
    (hnz : colorAmplitude P.geometry σ x ≠ 0) : x ∈ colorAllowed P.geometry σ := by
  refine ⟨fun i _ => hx.1 i, fun i j hij _ _ => hx.2 i j hij, ?_⟩
  intro i n hi
  by_contra hnot
  have hc : P.geometry.cutoff n (x i) = 0 :=
    cutoff_eq_zero_of_not_mem P.q.geometry P.sites n (x i) hnot
  apply hnz
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [hi, hc, mul_zero]

theorem colorTermENN_of_original (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N)
    (hx : x ∈ originalAllowed P.geometry) (hy : y ∈ originalAllowed P.geometry) :
    colorTermENN P σ x y = markedCoefficient P σ x y * sectorBridgeMass P σ x y := by
  rw [coefficient_sector_eq P hP]
  unfold colorTermENN
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h | h
    · have hz : colorAmplitude P.geometry σ x = 0 := by
        by_contra hnz
        exact h (amplitude_nonzero_mem P σ x hx hnz)
      simp only [hz, zero_mul, ENNReal.ofReal_zero]
    · have hz : colorAmplitude P.geometry σ y = 0 := by
        by_contra hnz
        exact h (amplitude_nonzero_mem P σ y hy hnz)
      simp only [hz, mul_zero, ENNReal.ofReal_zero, zero_mul]

theorem assignment_integral_bound (P : PathJob) (hP : P.Valid)
    (hsingle : MarkedKernelStatement P.s P.constants)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N) :
    (∫⁻ w in survival P.q.geometry P.q.N (radius P.q), assignmentWeight P σ w
      ∂freeBridge P.q.geometry P.q.N (delta P.q) x y) ≤
        markedCoefficient P σ x y * sectorBridgeMass P σ x y := by
  let μ (i : Fin P.q.N) := freeBridge P.q.geometry 1 (delta P.q) (fun _ => x i) (fun _ => y i)
  let ν (i : Fin P.q.N) := freeBridge P.q.geometry 1
    (kineticCoefficient 3 σ i * delta P.q) (fun _ => x i) (fun _ => y i)
  have (i : Fin P.q.N) : IsFiniteMeasure (μ i) := freeBridge_finite _ _ _ _ _
  have (i : Fin P.q.N) : IsFiniteMeasure (ν i) := freeBridge_finite _ _ _ _ _
  let f (i : {i : Fin P.q.N // σ i ≠ none}) (w : Path 1) :=
    binWeight P (markColor P σ i) (particle w 0)
  let g (i : {i : Fin P.q.N // σ i ≠ none}) :=
    (markedSurvival P (markColor P σ i)).indicator (fun _ => (1 : ℝ≥0∞))
  let c (i : {i : Fin P.q.N // σ i ≠ none}) :=
    ENNReal.ofReal (ell P.constants P.q P.event P.lam (markColor P σ i) *
      P.geometry.cutoff (markColor P σ i) (x i) * P.geometry.cutoff (markColor P σ i) (y i))
  have hf (i) : Measurable (f i) := (measurable_binWeight P _).comp
    (continuous_particle 1 0).measurable
  have hg (i) : Measurable (g i) := measurable_const.indicator (markedSurvival_open P _).measurableSet
  have heq (i : {i : Fin P.q.N // σ i = none}) : μ i = ν i := by
    simp only [μ, ν, kineticCoefficient, i.property, one_mul]
  have hb (i : {i : Fin P.q.N // σ i ≠ none}) :
      (∫⁻ w, f i w ∂μ i) ≤ c i * ∫⁻ w, g i w ∂ν i := by
    have hσ := some_markColor P σ i i.property
    have hi := lintegral_indicator (μ := ν i) (markedSurvival_open P (markColor P σ i)).measurableSet
      (fun _ => (1 : ℝ≥0∞))
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at hi
    rw [show g i = (markedSurvival P (markColor P σ i)).indicator (fun _ => (1 : ℝ≥0∞)) from rfl, hi]
    have hc : c i = ENNReal.ofReal (ell P.constants P.q P.event P.lam (markColor P σ i)) *
        ENNReal.ofReal (P.geometry.cutoff (markColor P σ i) (x i) *
          P.geometry.cutoff (markColor P σ i) (y i)) := by
      dsimp [c]
      rw [← ENNReal.ofReal_mul (ell_nonneg P hP _)]
      congr 1
      exact mul_assoc (ell P.constants P.q P.event P.lam (markColor P σ i))
        (P.geometry.cutoff (markColor P σ i) (x i)) (P.geometry.cutoff (markColor P σ i) (y i))
    rw [hc]
    simpa only [μ, ν, kineticCoefficient, hσ, f, markedSurvival, auxiliaryKernel] using
      single_marked_bound P hP hsingle (markColor P σ i) (x i) (y i)
  calc
    _ ≤ ∫⁻ w, (unmarkedSurvival P σ).indicator (fun _ => (1 : ℝ≥0∞)) (fun i => w i) *
        ∏ i : {i : Fin P.q.N // σ i ≠ none}, f i (w i) ∂Measure.pi μ :=
      assignment_integral_drop P hP σ x y
    _ ≤ (∏ i, c i) * ∫⁻ w, (unmarkedSurvival P σ).indicator (fun _ => (1 : ℝ≥0∞))
        (fun i => w i) * ∏ i : {i : Fin P.q.N // σ i ≠ none}, g i (w i) ∂Measure.pi ν :=
      masked_pi_compare (fun i => σ i = none) μ ν (unmarkedSurvival P σ)
        (unmarkedSurvival_open P hP σ).measurableSet f g hf hg c heq hb
    _ = _ := congrArg (fun a => markedCoefficient P σ x y * a)
      (sectorBridgeMass_integral P hP σ x y).symm

theorem testedENN_domination (P : PathJob) (hP : P.Valid)
    (hsingle : MarkedKernelStatement P.s P.constants) (x y : Configuration R3 P.q.N)
    (hx : x ∈ originalAllowed P.geometry) (hy : y ∈ originalAllowed P.geometry) :
    P.testedENN x y ≤ coloredENN P x y := by
  rw [testedENN_expansion, coloredENN]
  apply Finset.sum_le_sum
  intro σ _
  rw [colorTermENN_of_original P hP σ x y hx hy]
  exact assignment_integral_bound P hP hsingle σ x y

theorem MarkedColorDominationStatementV2_holds (P : PathJob) :
    SFLean.Full.Fix2.SAND.MarkedColorDominationStatementV2 P := by
  intro hP hfinite hsingle
  apply labelled_domination_of_enn P hfinite
  have hreal : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have hleb : SigmaFinite (SFLean.Full.Defs.Paths.configurationLebesgue P.q.N) := by
    unfold SFLean.Full.Defs.Paths.configurationLebesgue
    infer_instance
  have hposition : SigmaFinite (positionLaw P.q.geometry P.q.N) := by
    cases P.q.geometry with
    | torus L =>
      change SigmaFinite ((SFLean.Full.Defs.Paths.configurationLebesgue P.q.N).restrict
        (SFLean.Full.Defs.Paths.fundamentalCube P.q.N L))
      infer_instance
    | container U => exact hleb
  have : SigmaFinite P.law := by
    change SigmaFinite ((positionLaw P.q.geometry P.q.N).restrict (originalAllowed P.geometry))
    infer_instance
  have hs : ∀ᵐ x ∂P.law, x ∈ originalAllowed P.geometry :=
    ae_restrict_mem (originalAllowed_open P hP).measurableSet
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs, Measure.quasiMeasurePreserving_snd.ae hs]
    with xy hx hy
  exact testedENN_domination P hP hsingle xy.1 xy.2 hx hy

end SFLean.Full.W.F2SAN005
