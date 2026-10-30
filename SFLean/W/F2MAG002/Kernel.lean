module

public import SFLean.W.F2MAG002.Translation

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG002
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem ambientStart_startAmbient (N : ℕ) (X : Paths.Start N) :
    ambientStart (startAmbient X) = X := by
  funext i
  apply PiLp.ext
  intro c
  rfl

theorem embedded_euclideanDomain (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    (Z : Paths.Start g.N) :
    startAmbient Z ∈ euclideanDomain (embeddedProblem g M offset center field mode b R) ↔
      Z ∈ translatedStart offset '' Paths.containerAllowed g.N g.L g.exclusion g.shape := by
  change (Z ∈ interiorCube g.N M ∧
    Paths.projectConfiguration g.N M Z ∈ translatedDomain g M offset) ↔ _
  constructor
  · rintro ⟨hZ, V, hV, hproj⟩
    have hVi : V ∈ interiorCube g.N M := he (subset_closure hV)
    have hVZ : V = Z := by
      rw [← representative_project_of_interior hVi,
        ← representative_project_of_interior hZ, hproj]
    exact hVZ ▸ hV
  · intro hZ
    exact ⟨he (subset_closure hZ), Z, hZ, rfl⟩

theorem translated_euclideanDomain (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    (Z : Paths.Start g.N) :
    startAmbient (translatedStart offset Z) ∈
      euclideanDomain (embeddedProblem g M offset center field mode b R) ↔
      Z ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape := by
  rw [embedded_euclideanDomain g M offset center field mode b R he]
  constructor
  · rintro ⟨W, hW, hWZ⟩
    have h : W = Z := by
      funext i
      exact add_right_cancel (congrFun hWZ i)
    exact h ▸ hW
  · intro hZ
    exact ⟨Z, hZ, rfl⟩

theorem survival_translation_ae (hcell : R01CellStatement)
    (hkill : R05ContinuousKillingStatement) (g : Gas) (M : Length)
    (offset center field : R3) (mode : Bool) (b R : ℝ)
    (hp : Valid (embeddedProblem g M offset center field mode b R))
    (he : ContainerCellEmbedding g M offset) (t : Duration) (X Y : Paths.Start g.N)
    (hX : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape)
    (hY : Y ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape) :
    ∀ᵐ x ∂Paths.euclideanBridge g.N t X Y,
      (∀ s, Paths.projectConfiguration g.N M (pathTranslation g.N offset x s) ∈
        (embeddedProblem g M offset center field mode b R).domain) ↔
      x ∈ Paths.containerSurvives g.N g.L g.exclusion g.shape := by
  have hk := hkill hcell (embeddedProblem g M offset center field mode b R) hp t
    (physicalProjection g M offset X) (physicalProjection g M offset Y)
    (physicalProjection_mem g M offset center field mode b R X hX)
    (physicalProjection_mem g M offset center field mode b R Y hY)
  change ∀ᵐ x ∂Paths.euclideanBridge g.N t
      (Paths.representative g.N M (physicalProjection g M offset X))
      (Paths.representative g.N M (physicalProjection g M offset Y)), _ at hk
  rw [embedded_representative g M offset he X hX,
    embedded_representative g M offset he Y hY,
    ← euclideanBridge_translation g.N t X Y offset] at hk
  have ha := ae_of_ae_map (pathTranslation g.N offset).continuous.measurable.aemeasurable hk
  filter_upwards [ha] with x hx
  refine hx.trans ?_
  apply forall_congr'
  intro s
  exact translated_euclideanDomain g M offset center field mode b R he (x s)

theorem embedded_potential (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    (Z : Paths.Start g.N)
    (hZ : Z ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape) :
    (embeddedProblem g M offset center field mode b R).potential
      (physicalProjection g M offset Z) =
      if mode then centrifugalPotential center field (startAmbient Z) else 0 := by
  change (if mode then centrifugalPotential center field
    (startAmbient (fun i => Paths.representative g.N M (physicalProjection g M offset Z) i -
      offset)) else 0) = _
  rw [embedded_representative g M offset he Z hZ]
  simp only [translatedStart, add_sub_cancel_right]

theorem bridgeMultiplier_translation_of_survives (g : Gas) (M : Length)
    (offset center field : R3) (mode : Bool) (b R : ℝ)
    (he : ContainerCellEmbedding g M offset) (t : Duration) (x : Paths.ContainerPath g.N)
    (hs : x ∈ Paths.containerSurvives g.N g.L g.exclusion g.shape) :
    bridgeMultiplier (embeddedProblem g M offset center field mode b R) t
      (pathTranslation g.N offset x) =
    Complex.exp (-Complex.I * (inner ℝ field (euclideanArea center x) : ℂ) -
      ((t.val * ∫ s, (if mode then centrifugalPotential center field (startAmbient (x s))
        else 0) ∂timeLaw : ℝ) : ℂ)) := by
  classical
  have hproj : pathTranslation g.N offset x ∈ {z : Paths.ContainerPath g.N |
      ∀ s, Paths.projectConfiguration g.N M (z s) ∈
        (embeddedProblem g M offset center field mode b R).domain} := by
    intro s
    exact physicalProjection_mem g M offset center field mode b R (x s) (hs s)
  unfold bridgeMultiplier
  erw [Set.indicator_of_mem hproj]
  change Complex.exp (-Complex.I *
      (inner ℝ field (euclideanArea (center + offset) (pathTranslation g.N offset x)) : ℂ) -
      ((t.val * ∫ s, (embeddedProblem g M offset center field mode b R).potential
        (physicalProjection g M offset (x s)) ∂timeLaw : ℝ) : ℂ)) = _
  have hpot : (fun s => (embeddedProblem g M offset center field mode b R).potential
      (physicalProjection g M offset (x s))) =
      (fun s => if mode then centrifugalPotential center field (startAmbient (x s)) else 0) := by
    funext s
    exact embedded_potential g M offset center field mode b R he (x s) (hs s)
  rw [euclideanArea_translation, hpot]

theorem N19ContainerKernelStatementV2_holds :
    SFLean.Full.Fix2.MAG.N19ContainerKernelStatementV2 := by
  intro hcell hkill _ _ g _ M offset center field mode b R p hp he t X Y hX hY
  classical
  unfold kernel
  change (∫ x, bridgeMultiplier p t x ∂Paths.euclideanBridge g.N t
      (Paths.representative g.N M (physicalProjection g M offset X))
      (Paths.representative g.N M (physicalProjection g M offset Y))) = _
  rw [embedded_representative g M offset he X hX,
    embedded_representative g M offset he Y hY,
    ← euclideanBridge_translation g.N t X Y offset]
  erw [(pathTranslation g.N offset).toMeasurableEquiv.measurableEmbedding.integral_map]
  unfold containerKernel
  apply integral_congr_ae
  filter_upwards [survival_translation_ae hcell hkill g M offset center field mode b R
    hp he t X Y hX hY] with x hx
  by_cases hs : x ∈ Paths.containerSurvives g.N g.L g.exclusion g.shape
  · rw [Set.indicator_of_mem hs]
    exact bridgeMultiplier_translation_of_survives g M offset center field mode b R he t x hs
  · have hn : pathTranslation g.N offset x ∉ {z : Paths.ContainerPath g.N |
        ∀ s, Paths.projectConfiguration g.N M (z s) ∈ p.domain} := fun h => hs (hx.mp h)
    rw [Set.indicator_of_notMem hs]
    exact Set.indicator_of_notMem hn _

end SFLean.Full.W.F2MAG002
