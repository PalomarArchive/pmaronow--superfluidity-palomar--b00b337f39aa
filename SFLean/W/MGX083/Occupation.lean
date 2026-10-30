module

public import SFLean.Full.Magnetic.PotentialNodes
public import SFLean.W.OPW001.NamedLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX083

open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem torusLaw_eq (N : ℕ) (M : Paths.Length) :
    SFLean.Full.Operators.torusLaw N M =
      Measure.pi (fun _ : Fin N =>
        Measure.pi (fun _ : Fin 3 => (MeasureSpace.volume : Measure (AddCircle M.val)))) := by
  simp only [SFLean.Full.Operators.torusLaw, SFLean.Full.W.OPW001.circleLaw_eq]

theorem timeLaw_finite : IsFiniteMeasure timeLaw := by
  unfold timeLaw
  rw [SFLean.Full.W.OPW001.realLebesgue_eq]
  infer_instance

theorem coordinateWiener_finite (N : ℕ) : IsFiniteMeasure (coordinateWiener N) := by
  unfold coordinateWiener Paths.wiener Paths.noiseLaw
  infer_instance

theorem torusLaw_finite (p : Problem) :
    IsFiniteMeasure (SFLean.Full.Operators.torusLaw p.N p.M) := by
  rw [torusLaw_eq]
  infer_instance

theorem trajectory_continuous (p : Problem) (t : ℝ) :
    Continuous (fun z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
      trajectory p t z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z :
    ((Paths.Direction p.N → C(Paths.Time, ℝ)) × State p) × Paths.Time =>
      fun i c => z.1.2 i c +
        ((Real.sqrt (2*t) * z.1.1 (i,c) z.2 : ℝ) : AddCircle p.M.val))
  fun_prop

theorem trajectory_ae (p : Problem) (t : ℝ) (s : Paths.Time)
    (A : Set (State p))
    (hA : ∀ᵐ X ∂SFLean.Full.Operators.torusLaw p.N p.M, X ∈ A)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
    ∀ᵐ X ∂SFLean.Full.Operators.torusLaw p.N p.M,
      trajectory p t w X s ∈ A := by
  have : Fact (0 < p.M.val) := ⟨p.M.property⟩
  rw [torusLaw_eq] at hA ⊢
  have hμ : (Measure.pi (fun _ : Fin p.N =>
      Measure.pi (fun _ : Fin 3 => (MeasureSpace.volume : Measure (AddCircle p.M.val))))).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant _
  exact (quasiMeasurePreserving_add_right
    (Measure.pi (fun _ : Fin p.N =>
      Measure.pi (fun _ : Fin 3 => (MeasureSpace.volume : Measure (AddCircle p.M.val)))))
    (fun i c => ((Real.sqrt (2*t) * w (i,c) s : ℝ) : AddCircle p.M.val))).ae hA

theorem freeLaw_eval_ae (p : Problem) (t : ℝ) (s : Paths.Time)
    (A : Set (State p)) (hmA : MeasurableSet A)
    (hA : ∀ᵐ X ∂SFLean.Full.Operators.torusLaw p.N p.M, X ∈ A) :
    ∀ᵐ x ∂freeLaw p t, x s ∈ A := by
  have := torusLaw_finite p
  unfold freeLaw
  rw [ae_map_iff (trajectory_continuous p t).measurable.aemeasurable
    (hmA.preimage (ContinuousMap.measurable_eval s))]
  apply (Measure.ae_prod_iff_ae_ae
    (hmA.preimage ((ContinuousMap.measurable_eval s).comp
      (trajectory_continuous p t).measurable))).2
  exact Eventually.of_forall fun w => trajectory_ae p t s A hA w

theorem freeLaw_time_ae (p : Problem) (t : ℝ)
    (A : Set (State p)) (hmA : MeasurableSet A)
    (hA : ∀ᵐ X ∂SFLean.Full.Operators.torusLaw p.N p.M, X ∈ A) :
    ∀ᵐ x ∂freeLaw p t, ∀ᵐ s ∂timeLaw, x s ∈ A := by
  have := timeLaw_finite
  have := coordinateWiener_finite p.N
  have := torusLaw_finite p
  have : IsFiniteMeasure (freeLaw p t) := by unfold freeLaw; infer_instance
  have hm : MeasurableSet {z : Paths.Time × Path p | z.2 z.1 ∈ A} :=
    hmA.preimage (by fun_prop : Continuous (fun z : Paths.Time × Path p => z.2 z.1)).measurable
  exact (Measure.ae_ae_comm hm).mp
    (Eventually.of_forall fun s => freeLaw_eval_ae p t s A hmA hA)

theorem N15OccupationConvergenceStatement_holds :
    SFLean.Full.Magnetic.N15OccupationConvergenceStatement := by
  intro p hp V hV t _ht
  have := timeLaw_finite
  have hm : MeasurableSet {X | Tendsto (fun n => V n X) atTop (𝓝 (p.potential X))} :=
    measurableSet_tendsto_fun (fun n => (hV.1 n).1.measurable) hp.2.2.2.1
  filter_upwards [freeLaw_time_ae p t _ hm hV.2] with x hx
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Paths.Time => p.bound)
    (fun n => ((hV.1 n).1.comp x.continuous).aestronglyMeasurable)
    (integrable_const p.bound)
    (fun n => Eventually.of_forall fun s => by
      change |V n (x s)| ≤ p.bound
      exact (hV.1 n).2 (x s)) hx
  exact hlim.const_mul t

end SFLean.Full.W.MGX083
