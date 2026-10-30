module

public import SFLean.Full.Fix2.MAG.ContainerNodes
public import SFLean.W.PATH013.Domains

@[expose] public section

/-! Symmetrization and named-law integration on a genuine physical embedding. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.MAG
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem containerSymKernelV2 (hk : N19ContainerKernelStatementV2)
    (hcell : R01CellStatement) (hkill : R05ContinuousKillingStatement)
    (halg : N1AlgebraStatement) (h5 : N5BridgeAdditivityStatement)
    (g : Gas) (hg : ValidGas g) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ)
    (hp : Valid (embeddedProblem g M offset center field mode b R))
    (he : ContainerCellEmbedding g M offset) (t : Duration) (X Y : Paths.Start g.N)
    (hX : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape)
    (hY : Y ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape) :
    symKernel (embeddedProblem g M offset center field mode b R) t
      (physicalProjection g M offset X) (physicalProjection g M offset Y) =
        containerSymKernel g center field mode t X Y := by
  unfold symKernel containerSymKernel
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact hk hcell hkill halg h5 g hg M offset center field mode b R hp he
    t X (fun i => Y (σ i)) hX (containerAllowed_permute g σ Y hY)

theorem containerIntegralV2 (hlaws : N19ContainerNamedLawsStatementV2)
    (hlaw : R02NamedLawsStatement) (g : Gas) (hg : ValidGas g)
    (M : Length) (offset center field : R3) (mode : Bool) (b R : ℝ)
    (hp : Valid (embeddedProblem g M offset center field mode b R))
    (he : ContainerCellEmbedding g M offset)
    (f : Paths.Configuration g.N M → ℂ)
    (hf : IntegrableOn f (translatedDomain g M offset)
      (Operators.torusLaw g.N M)) :
    IntegrableOn (fun X => f (physicalProjection g M offset X))
      (Paths.containerAllowed g.N g.L g.exclusion g.shape) (Paths.configurationLebesgue g.N) ∧
    (∫ X in translatedDomain g M offset,
      f X ∂Operators.torusLaw g.N M) =
    ∫ X in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      f (physicalProjection g M offset X) ∂Paths.configurationLebesgue g.N := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  have hm : ((Paths.configurationLebesgue g.N).restrict
      (Paths.containerAllowed g.N g.L g.exclusion g.shape)).map
        (physicalProjection g M offset) =
      (Operators.torusLaw g.N M).restrict (translatedDomain g M offset) :=
    hlaws hlaw g hg M offset center field mode b R hp he
  have hi : Integrable f (((Paths.configurationLebesgue g.N).restrict
      (Paths.containerAllowed g.N g.L g.exclusion g.shape)).map
        (physicalProjection g M offset)) := by
    rw [hm]
    exact hf
  have hq : Measurable (physicalProjection g M offset) := by
    unfold physicalProjection Paths.projectConfiguration Paths.project translatedStart
    fun_prop
  exact ⟨hi.comp_measurable hq, by
    rw [← hm]
    exact integral_map hq.aemeasurable hi.aestronglyMeasurable⟩

theorem containerDiagonalV2 : N19ContainerDiagonalStatementV2 := by
  intro hk hlaws hcell hlaw hkill halg h5 g hg M offset center field mode b R p hp he hi
  obtain ⟨hi', heq⟩ := containerIntegralV2 hlaws hlaw g hg M offset center field mode b R
    hp he (fun X => symKernel p (beta g) X X) hi
  have hallowed : MeasurableSet (Paths.containerAllowed g.N g.L g.exclusion g.shape) :=
    (SFLean.Full.W.PATH013.isOpen_containerAllowed g.N g.L g.exclusion g.shape hg.2.2.1).measurableSet
  have hdiag : (fun X => symKernel p (beta g) (physicalProjection g M offset X)
      (physicalProjection g M offset X)) =ᵐ[
        (Paths.configurationLebesgue g.N).restrict
          (Paths.containerAllowed g.N g.L g.exclusion g.shape)]
      (fun X => containerSymKernel g center field mode (beta g) X X) :=
    ae_restrict_of_forall_mem hallowed fun X hX =>
      containerSymKernelV2 hk hcell hkill halg h5 g hg M offset center field mode b R
        hp he (beta g) X X hX hX
  exact ⟨hi'.congr hdiag, heq.trans (integral_congr_ae hdiag)⟩

end SFLean.Full.Fix2.MAG
