module

public import SFLean.Full.Magnetic.PotentialNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW011.Geometry
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX084
open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem torusLaw_finite (N : ℕ) (M : Length) :
    IsFiniteMeasure (SFLean.Full.Operators.torusLaw N M) := by
  rw [SFLean.Full.Operators.Fix.Reuse.OPW011.torusLaw_eq]
  infer_instance

theorem coordinateWiener_probability (N : ℕ) :
    IsProbabilityMeasure (coordinateWiener N) := by
  have : IsProbabilityMeasure Paths.noiseLaw := by
    unfold Paths.noiseLaw
    infer_instance
  have : IsProbabilityMeasure Paths.wiener := by
    unfold Paths.wiener
    infer_instance
  unfold coordinateWiener
  infer_instance

theorem trajectory_continuous (p : Problem) (t : ℝ) :
    Continuous (fun z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
      trajectory p t z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous
    (fun z : ((Paths.Direction p.N → C(Paths.Time, ℝ)) × State p) × Paths.Time =>
      fun i c => z.1.2 i c +
        ((Real.sqrt (2*t) * z.1.1 (i,c) z.2 : ℝ) : AddCircle p.M.val))
  fun_prop

theorem torus_translation (p : Problem) (Y : State p) :
    MeasurePreserving (fun X : State p => X + Y)
      (SFLean.Full.Operators.torusLaw p.N p.M)
      (SFLean.Full.Operators.torusLaw p.N p.M) := by
  let : Fact (0 < p.M.val) := ⟨p.M.property⟩
  simp only [SFLean.Full.Operators.torusLaw,
    SFLean.Full.Operators.Fix.Reuse.OPW011.circleLaw_eq]
  change MeasurePreserving (fun X : State p => fun i c => X i c + Y i c) _ _
  exact measurePreserving_pi _ _ fun i =>
    measurePreserving_pi _ _ fun c => measurePreserving_add_right _ (Y i c)

theorem endpoint_preserving (p : Problem) (t : ℝ) (s : Paths.Time) :
    MeasurePreserving (fun x : Path p => x s) (freeLaw p t)
      (SFLean.Full.Operators.torusLaw p.N p.M) := by
  have := coordinateWiener_probability p.N
  have := torusLaw_finite p.N p.M
  let shift (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (X : State p) : State p :=
    fun i c => X i c + ((Real.sqrt (2*t) * w (i,c) s : ℝ) : AddCircle p.M.val)
  have hshift (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
      MeasurePreserving (shift w) (SFLean.Full.Operators.torusLaw p.N p.M)
        (SFLean.Full.Operators.torusLaw p.N p.M) :=
    torus_translation p (fun i c =>
      ((Real.sqrt (2*t) * w (i,c) s : ℝ) : AddCircle p.M.val))
  have hprod := (MeasurePreserving.id (coordinateWiener p.N)).skew_product
    (g := shift) (by dsimp [shift, Function.uncurry]; fun_prop)
    (Eventually.of_forall fun w => (hshift w).map_eq)
  have hs := (measurePreserving_snd (μ := coordinateWiener p.N)
    (ν := SFLean.Full.Operators.torusLaw p.N p.M)).comp hprod
  refine ⟨ContinuousMap.measurable_eval s, ?_⟩
  unfold freeLaw
  rw [Measure.map_map (ContinuousMap.measurable_eval s)
    (trajectory_continuous p t).measurable]
  exact hs.map_eq

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  have hm : Measurable clampTime :=
    (show Continuous clampTime from by unfold clampTime; fun_prop).measurable
  constructor
  rw [timeLaw, Measure.map_apply hm MeasurableSet.univ]
  simp [SFLean.Full.Operators.realLebesgue,
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume, Real.volume_Icc]

end SFLean.Full.W.MGX084
