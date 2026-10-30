module

public import SFLean.W.CMM06.ContainerNative
public import SFLean.W.CMM06.ContainerKernel
public import SFLean.W.BHYP.Container
public import SFLean.W.CC01.CDT.KernelIdentification

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06.Container
open SFLean.Full.Contrib.CMM
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.W.F2OP008 (assembleConfiguration)

theorem integral_project (a : Application) (U : Set R3)
    (ha : (containerJob a U).Valid) (t : ℝ) (ht : 0 < t)
    (f : OriginalLabelled (containerJob a U).geometry) (X : Start a.q.N) :
    (∫ Y, SFLean.Full.Fix2.OP.containerKernel a.q.N U (radius (containerJob a U).q) t
      (assembleConfiguration X) Y * labelledEmbedding a U ha f Y
        ∂SFLean.Full.Operators.ambientLaw a.q.N) =
      ∫ Y, (originalKernel a U t X Y : ℂ) * f Y ∂(containerJob a U).law := by
  let μ := configurationLebesgue a.q.N
  let ν := SFLean.Full.Operators.ambientLaw a.q.N
  let A := originalAllowed (containerJob a U).geometry
  let p := assembleConfiguration (N := a.q.N)
  let F := labelledEmbedding a U ha f
  let k := SFLean.Full.Fix2.OP.containerKernel a.q.N U (radius (containerJob a U).q) t
  have hA : MeasurableSet A := (AMM17.geometry_colorBounds _ ha).2.2.2.2.1
  have hF : (fun Y => F (p Y)) =ᵐ[μ] A.indicator f :=
    (cellEquiv_project _ _).trans
      (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_coe μ A hA f)
  calc
    _ = ∫ Y, k (p X) (p Y) * F (p Y) ∂μ := by
      have hp := project_preserving a.q.N
      have hm' : AEStronglyMeasurable (fun Y => k (p X) Y * F Y) (μ.map p) := by
        rw [hp.map_eq]
        exact (((F2OP008.measurable_containerKernel _ _ _ ha.2.1.1.1 t).of_uncurry_left).mul
          (Lp.stronglyMeasurable F).measurable).aestronglyMeasurable
      have he := integral_map hp.measurable.aemeasurable hm'
      rw [hp.map_eq] at he
      exact he
    _ = ∫ Y, (originalKernel a U t X Y : ℂ) * A.indicator f Y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with Y hY
      rw [hY, originalKernel_project a U t ht X Y]
    _ = ∫ Y, (originalKernel a U t X Y : ℂ) * f Y ∂(containerJob a U).law := by
      change (∫ Y, (originalKernel a U t X Y : ℂ) * A.indicator f Y ∂μ) =
        ∫ Y, (originalKernel a U t X Y : ℂ) * f Y ∂μ.restrict A
      exact (integral_congr_ae (Filter.Eventually.of_forall fun Y => by
        by_cases hY : Y ∈ A <;> simp [hY])).trans (integral_indicator hA)

theorem basis_kernel_action (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (a : Application) (U : Set R3) (ha : (containerJob a U).Valid)
    (t : ℝ) (ht : 0 < t) (j : ℕ) :
    ∀ᵐ X ∂(containerJob a U).law,
      (∫ Y, (originalKernel a U t X Y : ℂ) *
        (originalInclusion (containerJob a U) ((originalHamiltonian a U ha).basis j)) Y
          ∂(containerJob a U).law) =
        (Real.exp (-t * (originalHamiltonian a U ha).energy j) : ℂ) *
          (originalInclusion (containerJob a U) ((originalHamiltonian a U ha).basis j)) X := by
  let f := originalInclusion (containerJob a U) ((originalHamiltonian a U ha).basis j)
  have hB : labelledEmbedding a U ha f = SFLean.Full.Operators.scalar
      (SFLean.Full.Operators.spectralJets
        (SFLean.Full.Operators.containerFormDomain a.q.N U (radius (containerJob a U).q))
        SFLean.Full.Operators.kinetic SFLean.Full.Operators.kineticPair j) := by
    change carrierEmbedding a U ha ((originalHamiltonian a U ha).basis j) = _
    rw [originalHamiltonian_basis, containerBasis_coe]
  have hq := CC01.CDT.eigenfunctions_of_heatKernel
    (SFLean.Full.W.BHYP.ContainerHeatKernelStatementV2_holds hFK)
      a.q.N ha.2.1.2.1 U (radius (containerJob a U).q) ha.2.1.1.1 ha.2.1.1.2.1
      (radius_pos _ ha) (application_allowed_nonempty a U ha) t ht j
  rw [← hB] at hq
  filter_upwards [ae_restrict_of_ae ((project_preserving a.q.N).quasiMeasurePreserving.ae hq),
    labelledEmbedding_project a U ha f] with X hX hfX
  rw [integral_project a U ha t ht f X, hfX] at hX
  exact hX

theorem originalHeatLinked (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (a : Application) (U : Set R3) (ha : (containerJob a U).Valid) :
    OriginalHeatLinked (containerJob a U) (originalHamiltonian a U ha) := by
  refine ⟨originalHamiltonian_regular a U ha, fun t ht => ?_⟩
  letI := originalLaw_finite a U ha
  let C := (endpointWeight a.q.N ⟨t, ht⟩ 0 0).toReal
  have hm := originalKernel_measurable a U ha t
  have hb := originalKernel_bounded a U t ht
  change RealKernelRepresents (containerJob a U).law
    ((SFLean.Full.Contrib.AMM.originalSymmetric (containerJob a U)).subtypeL.comp
      ((heat (originalHamiltonian a U ha) t).comp
        (SFLean.Full.Contrib.AMM.originalSymmetric (containerJob a U)).subtypeL.adjoint))
    (originalKernel a U t)
  apply kernelRepresents_of_basis (containerJob a U).law (originalKernel a U t) hm C hb
    (SFLean.Full.Contrib.AMM.originalSymmetric (containerJob a U)) (originalHamiltonian a U ha)
    (originalHamiltonian_regular a U ha) t ht (originalKernel_symmetric a U ha t)
    (kernelAction_mem a U ha t ht)
  intro j
  apply Lp.ext
  filter_upwards [kernelAction_coe (containerJob a U).law (originalKernel a U t) hm C hb
      ((originalHamiltonian a U ha).basis j : OriginalLabelled (containerJob a U).geometry),
    basis_kernel_action hFK a U ha t ht j,
    Lp.coeFn_smul (Real.exp (-t * (originalHamiltonian a U ha).energy j) : ℂ)
      ((originalHamiltonian a U ha).basis j : OriginalLabelled (containerJob a U).geometry)]
    with X h₀ h₁ h₂
  exact h₀.trans (h₁.trans h₂.symm)

end SFLean.Full.W.CMM06.Container
