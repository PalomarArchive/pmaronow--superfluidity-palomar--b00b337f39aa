module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.W.F2OP002.KernelBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.AMM
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Noise R3 Time)

theorem motionPath_measurable (u : ℝ) (y : R3) : Measurable (motionPath u y) := by
  let F (b : Fin 3 → C(Time, ℝ)) : SinglePath :=
    ⟨fun a => y+Real.sqrt (2*u) • WithLp.toLp 2 (fun c => b c a), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Fin 3 → C(Time, ℝ)) × Time =>
      y+Real.sqrt (2*u) • WithLp.toLp 2 (fun c => p.1 c p.2))
    fun_prop
  exact hF.measurable.comp (Measurable.of_eval fun c =>
    SFLean.Full.Defs.Paths.measurable_wienerPath.comp (measurable_pi_apply c))

theorem ConcatenationMeasurableStatement_holds : ConcatenationMeasurableStatement := by
  let : Fact ((0:ℝ) ≤ 1/2) := ⟨by norm_num⟩
  let : Fact ((1/2:ℝ) ≤ 1) := ⟨by norm_num⟩
  apply ContinuousMap.measurable_iff_eval.mpr
  intro a
  let f (p : SinglePath × SinglePath) : C(Icc (0:ℝ) (1/2), R3) :=
    ⟨fun t => p.1 (clampTime (2*t.val)), by unfold clampTime; fun_prop⟩
  let g (p : SinglePath × SinglePath) : C(Icc (1/2:ℝ) 1, R3) :=
    ⟨fun t => p.2 (clampTime (2*t.val-1)), by unfold clampTime; fun_prop⟩
  have hf (t) : Measurable (fun p => f p t) := by dsimp [f]; fun_prop
  have hg (t) : Measurable (fun p => g p t) := by dsimp [g]; fun_prop
  have hs : MeasurableSet {p : SinglePath × SinglePath | f p ⊤ = g p ⊥} :=
    measurableSet_eq_fun (hf ⊤) (hg ⊥)
  change Measurable (fun p : SinglePath × SinglePath => ContinuousMap.concat (f p) (g p) a)
  have heq : (fun p : SinglePath × SinglePath => ContinuousMap.concat (f p) (g p) a) =
      (fun p => if (f p) ⊤ = (g p) ⊥ then
        (if a.val ≤ 1/2 then ContinuousMap.IccExtendCM (f p) a.val
          else ContinuousMap.IccExtendCM (g p) a.val) else f p ⊥) := by
    funext p
    by_cases h : (f p) ⊤ = (g p) ⊥ <;> simp [ContinuousMap.concat, h]
  rw [heq]
  apply Measurable.ite hs
  · split_ifs <;> first | exact hf _ | exact hg _
  · exact hf ⊥

theorem FreeLawProbabilityStatement_holds : FreeLawProbabilityStatement := by
  intro t _ y
  have : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  have : IsProbabilityMeasure (Measure.pi (fun _ : Fin 3 => SFLean.Full.Defs.Paths.noiseLaw)) :=
    inferInstance
  have hm : IsProbabilityMeasure (motion t y) := by unfold motion; infer_instance
  have hb (x z : R3) : IsProbabilityMeasure (bridge t x z) := by
    have := SFLean.Full.W.F2OP002.normalizedEuclideanBridge_probability 1 (duration t)
      (fun _ => x) (fun _ => z)
    unfold bridge
    infer_instance
  refine ⟨hm, hb y, ?_⟩
  intro u z
  have := hb y u
  have := hb u z
  unfold twoLegs
  infer_instance

end SFLean.Full.W.AMM
