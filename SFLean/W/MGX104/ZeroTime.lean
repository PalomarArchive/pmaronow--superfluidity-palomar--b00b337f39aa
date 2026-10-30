module

public import SFLean.Full.Magnetic.SemigroupNodes
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX104
open SFLean.Full SFLean.Full.Defs SFLean.Full.Magnetic

theorem torusLaw_finite (N : ℕ) (M : Paths.Length) :
    IsFiniteMeasure (Operators.torusLaw N M) := by
  have : IsLocallyFiniteMeasure Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  have : IsFiniteMeasure (Operators.realLebesgue.restrict (Ico 0 M.val)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have : IsFiniteMeasure (Operators.circleLaw M) := by
    unfold Operators.circleLaw
    infer_instance
  unfold Operators.torusLaw
  infer_instance

theorem singleArea_const (a X : Paths.R3) :
    Paths.singleArea a (ContinuousMap.const Paths.Time X) = 0 := by
  have hz : ∀ m, Paths.singleLeftSum m a (ContinuousMap.const Paths.Time X) = 0 := by
    intro m
    simp [Paths.singleLeftSum, Paths.cross3]
  have ht : Tendsto (fun m => Paths.singleLeftSum m a
      (ContinuousMap.const Paths.Time X)) atTop (𝓝 0) := by
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Paths.R3))
      atTop (𝓝 0))
  rw [Paths.singleArea, ite_eq_left ⟨0, ht⟩]
  apply tendsto_nhds_unique ?_ ht
  exact Classical.epsilon_spec (p := fun v => Tendsto (fun m =>
    Paths.singleLeftSum m a (ContinuousMap.const Paths.Time X)) atTop (𝓝 v)) ⟨0, ht⟩

theorem chartPath_const (p : Problem) (X : State p) :
    chartPath p (ContinuousMap.const Paths.Time X) =
      ContinuousMap.const Paths.Time (Paths.representative p.N p.M X) := by
  simp [chartPath, continuous_const]
  rfl

theorem pathArea_const (p : Problem) (X : State p) :
    pathArea p (ContinuousMap.const Paths.Time X) = 0 := by
  unfold pathArea
  rw [chartPath_const]
  have hc (i : Fin p.N) : Paths.containerParticlePath p.N
      (ContinuousMap.const Paths.Time (Paths.representative p.N p.M X)) i =
      ContinuousMap.const Paths.Time (Paths.representative p.N p.M X i) := rfl
  simp only [hc, singleArea_const, Finset.sum_const_zero]

theorem multiplier_zero_const (p : Problem) (X : State p) :
    multiplier p 0 (ContinuousMap.const Paths.Time X) =
      p.domain.indicator (fun _ => (1 : ℂ)) X := by
  classical
  have hs : ContinuousMap.const Paths.Time X ∈ survival p ↔ X ∈ p.domain := by
    constructor
    · exact fun h => h Paths.zeroTime
    · exact fun h _ => h
  by_cases hX : X ∈ p.domain
  · simp [multiplier, hs.mpr hX, hX, pathArea_const, potentialIntegral]
  · simp [multiplier, mt hs.mp hX, hX]

theorem trajectory_zero (p : Problem)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (X : State p) :
    trajectory p 0 w X = ContinuousMap.const Paths.Time X := by
  ext s i c
  simp [trajectory]

theorem N8ZeroTimeStatement_holds : SFLean.Full.Magnetic.N8ZeroTimeStatement := by
  intro hconstruction hwiener p hp f
  have := (hwiener p.N).1
  have := torusLaw_finite p.N p.M
  let hf := (Lp.memLp f).indicator hp.2.1.measurableSet
  let g : Hilbert p := hf.toLp (p.domain.indicator (fun X => f X))
  have hg : (g : State p → ℂ) =ᵐ[Operators.torusLaw p.N p.M]
      p.domain.indicator (fun X => f X) := MemLp.coeFn_toLp hf
  have hfg : transition p 0 f = g := by
    apply ext_inner_left ℂ
    intro u
    have hpair := (hconstruction p hp 0 le_rfl).1 u f
    rw [hpair.2, L2.inner_def]
    have hm : Measurable (fun z :
        (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
        trajectory p 0 z.1 z.2) := by
      simp_rw [trajectory_zero]
      exact (by apply ContinuousMap.continuous_of_continuous_uncurry; fun_prop :
        Continuous (fun z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
          ContinuousMap.const Paths.Time z.2)).measurable
    rw [freeLaw, integral_map hm.aemeasurable hpair.1.aestronglyMeasurable]
    simp_rw [trajectory_zero, pathPairing, multiplier_zero_const,
      ContinuousMap.const_apply]
    rw [integral_fun_snd (fun X : State p =>
      star (u X) * p.domain.indicator (fun _ => (1 : ℂ)) X * f X)]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    apply integral_congr_ae
    filter_upwards [hg] with X hX
    rw [hX]
    by_cases h : X ∈ p.domain <;> simp [h, RCLike.inner_apply, mul_comm]
  exact hfg ▸ hg

end SFLean.Full.W.MGX104
