module

public import SFLean.Full.Magnetic.OpenSetNodes
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX079
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem point_rectangle (s : Fin 3 → Set ℝ) (hs : ∀ c, MeasurableSet (s c)) :
    Paths.euclideanLebesgue {X | ∀ c, X c ∈ s c} =
      ∏ c, Operators.realLebesgue (s c) := by
  have he : {X : Paths.R3 | ∀ c, X c ∈ s c} =
      WithLp.ofLp ⁻¹' (univ.pi s) := by ext X; simp
  rw [he, Paths.euclideanLebesgue,
    (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi hs).nullMeasurableSet, MeasureTheory.volume_pi, Measure.pi_pi]
  simp only [Operators.realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]

theorem configuration_flatten (N : ℕ) :
    (Paths.configurationLebesgue N).map
      (fun X : Paths.Start N => fun d : Paths.Direction N => X d.1 d.2) =
        Measure.pi (fun _ : Paths.Direction N => Operators.realLebesgue) := by
  letI : SigmaFinite Paths.euclideanLebesgue := by
    unfold Paths.euclideanLebesgue
    infer_instance
  letI : SigmaFinite Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have he : (fun X : Paths.Start N => fun d : Paths.Direction N => X d.1 d.2) ⁻¹'
      univ.pi s = univ.pi (fun i => {X : Paths.R3 | ∀ c, X c ∈ s (i, c)}) := by
    ext X
    simp only [mem_preimage, mem_univ_pi, mem_setOf_eq]
    exact ⟨fun h i c => h (i, c), fun h d => h d.1 d.2⟩
  rw [he, Paths.configurationLebesgue, Measure.pi_pi]
  simp_rw [point_rectangle (fun c => s (_, c)) (fun c => hs (_, c))]
  exact (Fintype.prod_prod_type (fun d : Paths.Direction N =>
    Operators.realLebesgue (s d))).symm

def pointCubeLaw (M : Length) : Measure Paths.R3 :=
  Paths.euclideanLebesgue.restrict {X | ∀ c, X c ∈ Ico 0 M.val}

theorem pointCube_toLp (M : Length) :
    MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → Paths.R3)
      (Measure.pi (fun _ : Fin 3 => Operators.realLebesgue.restrict (Ico 0 M.val)))
      (pointCubeLaw M) := by
  have h := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage
    (show MeasurableSet {X : Paths.R3 | ∀ c, X c ∈ Ico 0 M.val} from by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun c => measurableSet_Ico.preimage (by fun_prop))
  have he : (WithLp.toLp 2 : (Fin 3 → ℝ) → Paths.R3) ⁻¹'
      {X | ∀ c, X c ∈ Ico 0 M.val} = univ.pi (fun _ => Ico 0 M.val) := by
    ext X
    simp
  simpa only [he, MeasureTheory.volume_pi, Measure.restrict_pi_pi,
    pointCubeLaw, Paths.euclideanLebesgue,
    (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume,
    Operators.realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume] using h

theorem pointCube_project (M : Length) :
    (pointCubeLaw M).map (Paths.project M) =
      Measure.pi (fun _ : Fin 3 => Operators.circleLaw M) := by
  letI : IsFiniteMeasure (Operators.realLebesgue.restrict (Ico 0 M.val)) := by
    rw [Operators.realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]
    infer_instance
  rw [← (pointCube_toLp M).map_eq, Measure.map_map
    (show Measurable (Paths.project M) from by unfold Paths.project; fun_prop) (by fun_prop)]
  exact Measure.pi_map_pi (fun _ => (AddCircle.continuous_mk' M.val).measurable.aemeasurable)

theorem torus_laws (N : ℕ) (M : Length) :
    Paths.torusLebesgue N M = Operators.torusLaw N M := by
  letI : SigmaFinite Paths.euclideanLebesgue := by
    unfold Paths.euclideanLebesgue
    infer_instance
  letI : SigmaFinite (pointCubeLaw M) := by unfold pointCubeLaw; infer_instance
  letI : IsFiniteMeasure (Operators.realLebesgue.restrict (Ico 0 M.val)) := by
    rw [Operators.realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]
    infer_instance
  letI : IsFiniteMeasure (pointCubeLaw M) := by
    rw [← (pointCube_toLp M).map_eq]
    infer_instance
  have he : Paths.fundamentalCube N M = univ.pi
      (fun _ : Fin N => {X : Paths.R3 | ∀ c, X c ∈ Ico 0 M.val}) := by
    ext X
    simp [Paths.fundamentalCube]
  unfold Paths.torusLebesgue Paths.startLaw
  rw [he, Paths.configurationLebesgue, Measure.restrict_pi_pi]
  change (Measure.pi (fun _ : Fin N => pointCubeLaw M)).map
    (fun X i => Paths.project M (X i)) = _
  rw [Measure.pi_map_pi (fun _ => (show Continuous (Paths.project M) from by
    unfold Paths.project; fun_prop).measurable.aemeasurable)]
  simp_rw [pointCube_project]
  rfl

theorem R02NamedLawsStatement_holds : SFLean.Full.Magnetic.R02NamedLawsStatement := by
  refine ⟨torus_laws, ?_⟩
  intro N
  have he : startAmbient (N := N) = WithLp.toLp 2 ∘
      (fun X : Paths.Start N => fun d : Paths.Direction N => X d.1 d.2) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), configuration_flatten]
  have h := (PiLp.volume_preserving_toLp (Paths.Direction N)).map_eq
  simpa only [Operators.ambientLaw, Operators.realLebesgue,
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume, ← MeasureTheory.volume_pi,
    (EuclideanSpace.basisFun (Paths.Direction N) ℝ).addHaar_eq_volume] using h

end SFLean.Full.W.MGX079
