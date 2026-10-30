module

public import SFLean.Full.Fix2.MAG.NamedLaws
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG001
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

def ambientShift {N : ℕ} (offset : R3) (X : Operators.Ambient N) :
    Operators.Ambient N := X + startAmbient (fun _ => offset)

theorem ambientShift_preserving (N : ℕ) (offset : R3) :
    MeasurePreserving (ambientShift offset)
      (Operators.ambientLaw N) (Operators.ambientLaw N) := by
  unfold Operators.ambientLaw
  exact measurePreserving_add_right _ _

theorem startAmbient_ambientStart {N : ℕ} (X : Operators.Ambient N) :
    startAmbient (ambientStart X) = X := by
  apply PiLp.ext
  intro d
  rfl

theorem ambientStart_startAmbient {N : ℕ} (X : Paths.Start N) :
    ambientStart (startAmbient X) = X := by
  funext i
  apply PiLp.ext
  intro c
  rfl

theorem ambientStart_shift {N : ℕ} (offset : R3) (X : Operators.Ambient N) :
    ambientStart (ambientShift offset X) = translatedStart offset (ambientStart X) := by
  funext i
  apply PiLp.ext
  intro c
  rfl

theorem startAmbient_shift {N : ℕ} (offset : R3) (X : Paths.Start N) :
    startAmbient (translatedStart offset X) = ambientShift offset (startAmbient X) := by
  apply PiLp.ext
  intro d
  rfl

theorem ambientShift_neg_cancel {N : ℕ} (offset : R3) (X : Operators.Ambient N) :
    ambientShift (-offset) (ambientShift offset X) = X := by
  apply PiLp.ext
  intro d
  change (X d + offset d.2) + -offset d.2 = X d
  exact add_neg_cancel_right _ _

theorem ambientShift_cancel_neg {N : ℕ} (offset : R3) (X : Operators.Ambient N) :
    ambientShift offset (ambientShift (-offset) X) = X := by
  simpa only [neg_neg] using ambientShift_neg_cancel (-offset) X

theorem containerAllowed_ambientStart (g : Gas) (X : Operators.Ambient g.N) :
    ambientStart X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape ↔
      X ∈ Operators.containerAllowed g.N (container g) g.exclusion := by
  simp only [Paths.containerAllowed, Operators.containerAllowed, mem_setOf_eq,
    container, Paths.dilatedContainer, Operators.dilate, ambientStart, dist_eq_norm]

theorem euclideanDomain_eq_shift (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset) :
    euclideanDomain (embeddedProblem g M offset center field mode b R) =
      ambientShift offset '' Operators.containerAllowed g.N (container g) g.exclusion := by
  change {Z : Operators.Ambient g.N | ambientStart Z ∈ interiorCube g.N M ∧
    Paths.projectConfiguration g.N M (ambientStart Z) ∈ translatedDomain g M offset} = _
  ext Z
  constructor
  · rintro ⟨hZ, X, ⟨Y, hY, rfl⟩, hproj⟩
    have hYcell := he (subset_closure ⟨Y, hY, rfl⟩)
    have heq : translatedStart offset Y = ambientStart Z :=
      projection_injective_fundamental g.N M
        (fun i c => Ioo_subset_Ico_self (hYcell i c))
        (fun i c => Ioo_subset_Ico_self (hZ i c)) hproj
    refine ⟨startAmbient Y, ?_, ?_⟩
    · exact (containerAllowed_ambientStart g _).mp
        (by simpa only [ambientStart_startAmbient] using hY)
    · rw [← startAmbient_shift, heq, startAmbient_ambientStart]
  · rintro ⟨X, hX, rfl⟩
    have hA := (containerAllowed_ambientStart g X).mpr hX
    have hcell := he (subset_closure ⟨ambientStart X, hA, rfl⟩)
    refine ⟨?_, ?_⟩
    · simpa only [ambientStart_shift] using hcell
    · exact ⟨translatedStart offset (ambientStart X),
        ⟨ambientStart X, hA, rfl⟩, by rw [ambientStart_shift]⟩

def shiftL2 (N : ℕ) (offset : R3) :
    Operators.ContainerL2 N →ₗᵢ[ℂ] Operators.ContainerL2 N :=
  Lp.compMeasurePreservingₗᵢ ℂ (ambientShift (-offset)) (ambientShift_preserving N (-offset))

theorem shiftL2_coeFn {N : ℕ} (offset : R3) (f : Operators.ContainerL2 N) :
    shiftL2 N offset f =ᵐ[Operators.ambientLaw N] f ∘ ambientShift (-offset) :=
  Lp.coeFn_compMeasurePreserving f (ambientShift_preserving N (-offset))

theorem shiftL2_neg_cancel {N : ℕ} (offset : R3) (f : Operators.ContainerL2 N) :
    shiftL2 N (-offset) (shiftL2 N offset f) = f := by
  apply Lp.ext
  filter_upwards [shiftL2_coeFn (-offset) (shiftL2 N offset f),
    (ambientShift_preserving N offset).quasiMeasurePreserving.ae_eq_comp
      (shiftL2_coeFn offset f)] with X hX hY
  simp only [neg_neg] at hX
  simpa only [Function.comp_apply, neg_neg, ambientShift_neg_cancel] using hX.trans hY

theorem shiftL2_supported (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    (f : Operators.ContainerL2 g.N)
    (hf : Supported (Operators.ambientLaw g.N)
      (Operators.containerAllowed g.N (container g) g.exclusion) f) :
    Supported (Operators.ambientLaw g.N)
      (euclideanDomain (embeddedProblem g M offset center field mode b R))
      (shiftL2 g.N offset f) := by
  filter_upwards [shiftL2_coeFn offset f,
    (ambientShift_preserving g.N (-offset)).quasiMeasurePreserving.ae hf] with X hX hY
  intro hout
  rw [hX]
  apply hY
  intro hin
  apply hout
  rw [euclideanDomain_eq_shift g M offset center field mode b R he]
  exact ⟨ambientShift (-offset) X, hin, ambientShift_cancel_neg offset X⟩

theorem representative_measurable (N : ℕ) (M : Length) :
    Measurable (Paths.representative N M) := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  have hm : Measurable (AddCircle.equivIco M.val 0) :=
    measurable_of_continuousOn_compl_singleton 0 (fun x hx =>
      (AddCircle.continuousAt_equivIco M.val 0 hx).continuousWithinAt)
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  exact (measurable_subtype_coe.comp hm).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i))

theorem representative_ae (hlaws : R02NamedLawsStatement) (N : ℕ) (M : Length)
    (P : Operators.Ambient N → Prop) (hP : ∀ᵐ X ∂Operators.ambientLaw N, P X) :
    ∀ᵐ X ∂Operators.torusLaw N M,
      P (startAmbient (Paths.representative N M X)) := by
  have hs : MeasurePreserving (startAmbient (N := N))
      (Paths.configurationLebesgue N) (Operators.ambientLaw N) :=
    ⟨by unfold startAmbient; fun_prop, hlaws.2 N⟩
  have hfund : MeasurableSet (Paths.fundamentalCube N M) := by
    simp only [Paths.fundamentalCube, setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun c =>
      measurableSet_Ico.preimage (by fun_prop)
  have hq : Measurable (Paths.projectConfiguration N M) := by
    unfold Paths.projectConfiguration Paths.project
    fun_prop
  have hc : Measurable (fun X => startAmbient (Paths.representative N M X)) :=
    hs.measurable.comp (representative_measurable N M)
  have hm : (Operators.torusLaw N M).map
      (fun X => startAmbient (Paths.representative N M X)) =
      ((Paths.configurationLebesgue N).restrict (Paths.fundamentalCube N M)).map
        startAmbient := by
    rw [← hlaws.1 N M, Paths.torusLebesgue, Measure.map_map hc hq]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hfund] with X hX
    exact congrArg startAmbient (representative_project_of_fundamental hX)
  have hle : (Operators.torusLaw N M).map
      (fun X => startAmbient (Paths.representative N M X)) ≤ Operators.ambientLaw N := by
    rw [hm, ← hlaws.2 N]
    exact Measure.map_mono Measure.restrict_le_self hs.measurable
  exact (show Measure.QuasiMeasurePreserving
    (fun X => startAmbient (Paths.representative N M X)) _ _ from
      ⟨hc, hle.absolutelyContinuous⟩).ae hP

theorem containerChartMaps_exists (hlaws : R02NamedLawsStatement) (hR0 : R0Statement)
    (g : Gas) (M : Length) (offset center field : R3) (mode : Bool) (b R : ℝ)
    (hp : Valid (embeddedProblem g M offset center field mode b R))
    (he : ContainerCellEmbedding g M offset) :
    ∃ E F, ContainerChartMaps g
      (embeddedProblem g M offset center field mode b R) offset rfl E F := by
  obtain ⟨E, F, hEF, _⟩ := hR0 _ hp
  let U := (shiftL2 g.N offset).toContinuousLinearMap
  let V := (shiftL2 g.N (-offset)).toContinuousLinearMap
  refine ⟨E.comp U, V.comp F, ?_, ?_, ?_⟩
  · intro f hf
    have hs := shiftL2_supported g M offset center field mode b R he f hf
    have hE := hEF.1 (shiftL2 g.N offset f) hs
    constructor
    · exact hE.1.trans ((shiftL2 g.N offset).norm_map f)
    · change shiftL2 g.N (-offset) (F (E (shiftL2 g.N offset f))) = f
      rw [hE.2]
      exact shiftL2_neg_cancel offset f
  · intro f
    have hcoef := representative_ae hlaws g.N M
      (fun X => shiftL2 g.N offset f X = f (ambientShift (-offset) X))
      (shiftL2_coeFn offset f)
    filter_upwards [hEF.2.2.1 (shiftL2 g.N offset f), hcoef] with X hX hY
    intro hdom
    change E (shiftL2 g.N offset f) X = _
    rw [hX hdom]
    change shiftL2 g.N offset f (startAmbient (Paths.representative g.N M X)) =
      f (startAmbient (fun i => Paths.representative g.N M X i - offset))
    rw [hY]
    congr 1
  · intro f
    exact hEF.2.2.2.1 (U f)

end SFLean.Full.W.F2MAG001
