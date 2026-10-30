module

public import SFLean.W.NIX033.CutoffMetric
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX033
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureTheory.volume : Measure (AddCircle L.val)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  simpa only [circleLaw, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (N : ℕ) (L : Length) :
    torusLaw N L = (MeasureTheory.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem torusLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (torusLaw N L) := by
  rw [torusLaw_eq]
  infer_instance

theorem torusLaw_leftInvariant (N : ℕ) (L : Length) :
    (torusLaw N L).IsAddLeftInvariant := by
  rw [torusLaw_eq, MeasureTheory.volume_pi, MeasureTheory.volume_pi]
  exact Measure.pi.isAddLeftInvariant _

theorem measurable_representative (N : ℕ) (L : Length) : Measurable (representative N L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro c
  exact (measurable_subtype_coe.comp (AddCircle.measurableEquivIco L.val 0).measurable).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply j))

def flatten (N : ℕ) : Lift N ≃L[ℝ] Ambient N :=
  { toLinearEquiv :=
      { toFun := fun Y => WithLp.toLp 2 (fun p => Y p.1 p.2)
        invFun := fun Y j c => Y (j, c)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem flatten_apply (N : ℕ) (Y : Lift N) (p : Direction N) :
    flatten N Y p = Y p.1 p.2 := rfl

theorem flatten_single (N : ℕ) (p : Direction N) :
    flatten N (Pi.single p.1 (Pi.single p.2 1)) =
      EuclideanSpace.basisFun (Direction N) ℝ p := by
  ext q
  by_cases h₁ : q.1 = p.1 <;> by_cases h₂ : q.2 = p.2 <;>
    simp [flatten_apply, EuclideanSpace.basisFun_apply, Prod.ext_iff, h₁, h₂]

theorem lift_project (N : ℕ) (L : Length) (Y : Lift N) :
    euclideanProject N L (flatten N Y) = project N L Y := rfl

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    project N L (representative N L X) = X := OAI.HardSphere.project_representative N L X

theorem project_add (N : ℕ) (L : Length) (X Y : Lift N) :
    project N L (X + Y) = project N L X + project N L Y :=
  OAI.HardSphere.project_add X Y

theorem project_sub (N : ℕ) (L : Length) (X Y : Lift N) :
    project N L (X - Y) = project N L X - project N L Y :=
  OAI.HardSphere.project_sub X Y

theorem liftLaw_map (N : ℕ) (L : Length) :
    (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin 3 =>
      realLebesgue.restrict (Ico 0 L.val)))).map (project N L) = torusLaw N L := by
  have hr : realLebesgue = (MeasureTheory.volume : Measure ℝ) := rfl
  let : IsFiniteMeasure (realLebesgue.restrict (Ico 0 L.val)) := by
    rw [hr]
    infer_instance
  have hm : Measurable (fun x : ℝ => (x : AddCircle L.val)) :=
    AddCircle.measurable_mk'
  have hp := Measure.pi_map_pi (μ := fun _ : Fin 3 => realLebesgue.restrict (Ico 0 L.val))
    (fun _ => hm.aemeasurable)
  have hq := Measure.pi_map_pi
    (μ := fun _ : Fin N => Measure.pi (fun _ : Fin 3 =>
      realLebesgue.restrict (Ico 0 L.val)))
    (fun _ => (measurable_pi_lambda fun c => hm.comp (measurable_pi_apply c)).aemeasurable)
  simp only [Function.comp_apply] at hq
  rw [hp] at hq
  exact hq

theorem ae_project_of_ae_lift (N : ℕ) (L : Length) (P : Configuration N L → Prop)
    (hPm : MeasurableSet {X | P X})
    (hP : ∀ᵐ Y ∂(Measure.pi (fun _ : Fin N => Measure.pi
      (fun _ : Fin 3 => realLebesgue))), P (project N L Y)) :
    ∀ᵐ X ∂torusLaw N L, P X := by
  let : SigmaFinite realLebesgue := by
    change SigmaFinite (MeasureTheory.volume : Measure ℝ)
    infer_instance
  let S : Set (Lift N) := Set.univ.pi (fun _ : Fin N =>
    Set.univ.pi (fun _ : Fin 3 => Ico 0 L.val))
  have he : (Measure.pi (fun _ : Fin N => Measure.pi
      (fun _ : Fin 3 => realLebesgue))).restrict S =
      Measure.pi (fun _ : Fin N => Measure.pi
        (fun _ : Fin 3 => realLebesgue.restrict (Ico 0 L.val))) := by
    rw [Measure.restrict_pi_pi]
    simp_rw [Measure.restrict_pi_pi]
  have hr := ae_mono (Measure.restrict_le_self (s := S)) hP
  rw [he] at hr
  rw [← liftLaw_map]
  have hpj : Measurable (project N L) := (OAI.HardSphere.continuous_project N L).measurable
  exact (ae_map_iff hpj.aemeasurable hPm).mpr hr

theorem differentiable_lift_representative {N : ℕ} (L : Length)
    (f : Configuration N L → ℝ) (K : ℝ≥0)
    (hf : LipschitzWith K (fun Y : Lift N => f (project N L Y))) :
    ∀ᵐ X ∂torusLaw N L,
      DifferentiableAt ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X) := by
  have hr : realLebesgue = (MeasureTheory.volume : Measure ℝ) := rfl
  have ha : ∀ᵐ Y ∂(Measure.pi (fun _ : Fin N => Measure.pi
      (fun _ : Fin 3 => realLebesgue))),
      DifferentiableAt ℝ (fun Y : Lift N => f (project N L Y)) Y := by
    change ∀ᵐ Y ∂(MeasureTheory.volume : Measure (Lift N)), _
    exact hf.ae_differentiableAt
  apply ae_project_of_ae_lift N L _
    ((measurableSet_of_differentiableAt ℝ _).preimage (measurable_representative N L))
  filter_upwards [ha] with Y hY
  have hfun : (fun Z : Lift N => f (project N L
      (Z + (Y - representative N L (project N L Y))))) =
      (fun Z : Lift N => f (project N L Z)) := by
    funext Z
    rw [project_add, project_sub,
      project_representative, sub_self, add_zero]
  have h := (differentiableAt_comp_add_right
    (f := fun Z : Lift N => f (project N L Z))
    (x := representative N L (project N L Y))
    (Y - representative N L (project N L Y))).mpr (by
      convert hY using 1 <;> abel)
  rw [hfun] at h
  exact h

end SFLean.Full.W.NIX033
