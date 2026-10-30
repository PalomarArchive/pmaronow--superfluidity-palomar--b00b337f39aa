module

public import SFLean.W.AMM45.SplitLaws

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.AMM45

open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

@[fun_prop] theorem stoppedPath_continuous (a : Time) :
    Continuous (fun z : SinglePath => stoppedPath z a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time => p.1 (clampTime (min p.2.val a.val)))
  unfold clampTime
  fun_prop

@[fun_prop] theorem futurePath_continuous (a : Time) :
    Continuous (fun z : SinglePath => futurePath z a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time =>
    p.1 (clampTime (a.val + (1 - a.val) * p.2.val)))
  unfold clampTime
  fun_prop

theorem motion_integral_measurable (v : ℝ) (g : SinglePath → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun y : R3 => ∫⁻ w, g w ∂motion v y) := by
  let := coordinate_probability
  have h : Measurable (fun y : R3 => ∫⁻ x, g (assemble v y x) ∂coordinateLaw) :=
    Measurable.lintegral_prod_right (f := fun y x => g (assemble v y x))
      (hg.comp (assemble_joint_continuous v).measurable)
  convert h using 1
  funext y
  rw [motion_coordinate, lintegral_map hg (assemble_continuous v y).measurable]

theorem DeterministicMarkovStatement_holds :
    SFLean.Full.Thermal.Slab.DeterministicMarkovStatement := by
  intro u hu y a f g hf hg
  let := coordinate_probability
  let P := pastAssemble u y a
  let J (p : ScalarPaths × ScalarPaths) := f (P p.1) * g (assemble u (P p.1 a) p.2)
  let K (p : ScalarPaths) := f (P p) *
    (∫⁻ w, g w ∂motion (u * (1 - a.val)) (P p a))
  have hP : Continuous P := pastAssemble_continuous u y a
  have hJ : Measurable J := by
    apply (hf.comp (hP.comp continuous_fst).measurable).mul
    exact hg.comp ((assemble_joint_continuous u).comp
      (((continuous_eval_const a).comp (hP.comp continuous_fst)).prodMk
        continuous_snd)).measurable
  have hK : Measurable K :=
    (hf.comp hP.measurable).mul
      ((motion_integral_measurable _ g hg).comp
        ((continuous_eval_const a).comp hP).measurable)
  have hleft : Measurable (fun z : SinglePath =>
      f (stoppedPath z a) * g (futurePath z a)) :=
    (hf.comp (stoppedPath_continuous a).measurable).mul
      (hg.comp (futurePath_continuous a).measurable)
  have hright : Measurable (fun z : SinglePath => f (stoppedPath z a) *
      (∫⁻ w, g w ∂motion (u * (1 - a.val)) (z a))) :=
    (hf.comp (stoppedPath_continuous a).measurable).mul
      ((motion_integral_measurable _ g hg).comp (ContinuousMap.measurable_eval a))
  calc
    (∫⁻ z, f (stoppedPath z a) * g (futurePath z a) ∂motion u y) =
        ∫⁻ x, f (stoppedPath (assemble u y x) a) *
          g (futurePath (assemble u y x) a) ∂coordinateLaw := by
      rw [motion_coordinate, lintegral_map hleft (assemble_continuous u y).measurable]
    _ = ∫⁻ x, J (coordPrefix a x, coordSuffix a x) ∂coordinateLaw := by
      apply lintegral_congr
      intro x
      rw [futureAssemble_suffix, ← pastAssemble_prefix]
    _ = ∫⁻ p, J p ∂(coordinateLaw.map (coordPrefix a)).prod
        (coordinateLaw.map (coordSuffix a)) := by
      rw [← coordinate_split_law,
        lintegral_map hJ ((coordPrefix_continuous a).prodMk
          (coordSuffix_continuous a)).measurable]
    _ = ∫⁻ p, K p ∂coordinateLaw.map (coordPrefix a) := by
      rw [lintegral_prod _ hJ.aemeasurable]
      apply lintegral_congr
      intro p
      change (∫⁻ q, f (P p) * g (assemble u (P p a) q)
        ∂coordinateLaw.map (coordSuffix a)) = K p
      rw [lintegral_const_mul (f := fun q => g (assemble u (P p a) q)) _
        (hg.comp (assemble_continuous u (P p a)).measurable),
        suffix_integral u hu.le (P p a) a g hg]
    _ = ∫⁻ x, K (coordPrefix a x) ∂coordinateLaw :=
      lintegral_map hK (coordPrefix_continuous a).measurable
    _ = ∫⁻ z, f (stoppedPath z a) *
        (∫⁻ w, g w ∂motion (u * (1 - a.val)) (z a)) ∂motion u y := by
      rw [motion_coordinate, lintegral_map hright (assemble_continuous u y).measurable]
      apply lintegral_congr
      intro x
      dsimp only [K, P]
      rw [pastAssemble_prefix, stoppedPath_at_stop]

end SFLean.Full.W.AMM45
