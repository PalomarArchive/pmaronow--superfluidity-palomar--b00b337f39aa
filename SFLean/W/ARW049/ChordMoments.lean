module

public import SFLean.Full.Area.SeriesNodes
public import OAI.Analysis.HardSphere.Bridges.PartialIndex
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW049
open SFLean.Full.Defs.Paths SFLean.Full.Area

def scalarIncrement (s t : Time) (ω : Noise) : ℝ :=
  wienerPath ω t - wienerPath ω s

lemma scalarEval_memLp (t : Time) :
    MemLp (fun ω => wienerPath ω t) 2 noiseLaw :=
  (OAI.HardSphere.Wiener.path_eval_law t).hasGaussianLaw.memLp_two

lemma scalarEval_covariance (s t : Time) :
    ProbabilityTheory.covariance (fun ω => wienerPath ω s)
      (fun ω => wienerPath ω t) noiseLaw = min s.val t.val :=
  OAI.HardSphere.Wiener.path_covariance s t

lemma scalarIncrement_measurable (s t : Time) : Measurable (scalarIncrement s t) :=
  ((ContinuousMap.measurable_eval t).comp measurable_wienerPath).sub
    ((ContinuousMap.measurable_eval s).comp measurable_wienerPath)

lemma scalarIncrement_memLp (s t : Time) : MemLp (scalarIncrement s t) 2 noiseLaw :=
  (scalarEval_memLp t).sub (scalarEval_memLp s)

lemma scalarIncrement_mean (s t : Time) :
    (∫ ω, scalarIncrement s t ω ∂noiseLaw) = 0 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  unfold scalarIncrement
  rw [integral_sub ((scalarEval_memLp t).integrable (by norm_num))
    ((scalarEval_memLp s).integrable (by norm_num))]
  change (∫ ω, OAI.HardSphere.Wiener.path ω t ∂OAI.HardSphere.Wiener.law) -
    (∫ ω, OAI.HardSphere.Wiener.path ω s ∂OAI.HardSphere.Wiener.law) = 0
  rw [OAI.HardSphere.Wiener.path_mean, OAI.HardSphere.Wiener.path_mean, sub_self]

lemma scalarIncrement_secondMoment (s t : Time) (hst : s.val ≤ t.val) :
    (∫ ω, scalarIncrement s t ω * scalarIncrement s t ω ∂noiseLaw) =
      t.val - s.val := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  calc
    _ = ProbabilityTheory.covariance (scalarIncrement s t) (scalarIncrement s t)
        noiseLaw := by
      simp only [ProbabilityTheory.covariance, scalarIncrement_mean, sub_zero]
    _ = t.val - s.val := by
      rw [show scalarIncrement s t = (fun ω => wienerPath ω t - wienerPath ω s) from rfl,
        covariance_fun_sub_fun_sub (scalarEval_memLp t) (scalarEval_memLp s)
          (scalarEval_memLp t) (scalarEval_memLp s)]
      simp only [scalarEval_covariance, min_self, min_eq_left hst, min_eq_right hst]
      ring

lemma seriesIncrement_memLp (s t : Time) :
    MemLp (fun ξ => seriesPath ξ t - seriesPath ξ s) 2 noise3Law := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  apply MemLp.of_eval_piLp
  intro i
  exact (scalarIncrement_memLp s t).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i)

lemma seriesIncrement_secondMoment (s t : Time) (hst : s.val ≤ t.val)
    (i j : Fin 3) :
    (∫ ξ, (seriesPath ξ t - seriesPath ξ s) i *
      (seriesPath ξ t - seriesPath ξ s) j ∂noise3Law) =
      (t.val - s.val) * delta i j := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hp := scalarIncrement_memLp s t
  have hc (c : Fin 3) : MemLp (fun ξ : Noise3 => scalarIncrement s t (ξ c)) 2
      (Measure.pi (fun _ : Fin 3 => noiseLaw)) :=
    hp.comp_measurePreserving (measurePreserving_eval _ c)
  change (∫ ξ : Noise3, scalarIncrement s t (ξ i) * scalarIncrement s t (ξ j)
    ∂Measure.pi (fun _ : Fin 3 => noiseLaw)) = _
  by_cases hij : i = j
  · subst j
    rw [integral_comp_eval (μ := fun _ : Fin 3 => noiseLaw) (i := i)
      (f := fun ω => scalarIncrement s t ω * scalarIncrement s t ω)
      (hp.integrable_mul hp).aestronglyMeasurable,
      scalarIncrement_secondMoment s t hst]
    simp [delta]
  · have hind : IndepFun (fun ξ : Noise3 => scalarIncrement s t (ξ i))
        (fun ξ => scalarIncrement s t (ξ j)) (Measure.pi (fun _ : Fin 3 => noiseLaw)) :=
      (iIndepFun_pi (μ := fun _ : Fin 3 => noiseLaw)
        (fun _ => (scalarIncrement_measurable s t).aemeasurable)).indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral (hc i).aestronglyMeasurable
      (hc j).aestronglyMeasurable,
      integral_comp_eval (μ := fun _ : Fin 3 => noiseLaw) (i := i)
        hp.aestronglyMeasurable, scalarIncrement_mean]
    simp [delta, hij]

lemma dyadic_mesh_gap (m : ℕ) (k : Fin (2^m)) :
    (meshTime m (k.val+1)).val - (meshTime m k.val).val = (1/2 : ℝ)^m := by
  have hval (n : ℕ) (hn : n ≤ 2^m) :
      (meshTime m n).val = (n : ℝ)/(2 : ℝ)^m := by
    apply min_eq_right
    apply (div_le_one (by positivity : 0 < (2 : ℝ)^m)).2
    exact_mod_cast hn
  rw [hval (k.val+1) (by omega), hval k.val (by omega)]
  push_cast
  rw [div_pow]
  ring

theorem WienerChordMomentsStatement_holds :
    SFLean.Full.Area.WienerChordMomentsStatement := by
  intro m k
  have hst : (meshTime m k.val).val ≤ (meshTime m (k.val+1)).val := by
    apply sub_nonneg.mp
    rw [dyadic_mesh_gap]
    positivity
  refine ⟨seriesIncrement_memLp _ _, ?_⟩
  intro i j
  change (∫ ξ, (seriesPath ξ (meshTime m (k.val+1)) - seriesPath ξ (meshTime m k.val)) i *
    (seriesPath ξ (meshTime m (k.val+1)) - seriesPath ξ (meshTime m k.val)) j
    ∂noise3Law) = _
  rw [seriesIncrement_secondMoment _ _ hst, dyadic_mesh_gap]

end SFLean.Full.W.ARW049
