module

public import SFLean.W.CFIX.Dictionaries
public import SFLean.W.CCAL67.Integrability
public import SFLean.W.CRM08.Semigroup
public import SFLean.W.CRM08.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFIX02
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib
open SFLean.Full.W.THW007

def coordinateJet (U : Set Operators.R3) (j : ℕ) :
    HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j ≃L[ℂ]
    Operators.ContainerJet j :=
  (jetEquiv (.container (CCAL.pointEquiv ⁻¹' U)) j).trans (CCAL54.jetTransport j)

theorem coordinateJet_scalar (U : Set Operators.R3) (j : ℕ)
    (u : HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j) :
    Operators.scalar (coordinateJet U j u) = CCAL54.scalarTransport j (Operators.scalar u) :=
  rfl

theorem coordinateJet_domain (U : Set Operators.R3) (r : ℝ) (j : ℕ)
    (u : HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j) :
    u ∈ CCAL67.labelledForm (.container (CCAL.pointEquiv ⁻¹' U)) r j ↔
      coordinateJet U j u ∈ BHYP.euclideanFormDomain (Direction j)
        (Operators.containerAllowed j U r) := by
  rw [← CFIX.euclideanFormDomain_false]
  exact CCAL54.jetTransport_mem_domain j U r false (jetEquiv (.container (CCAL.pointEquiv ⁻¹' U)) j u)

theorem coordinateJet_images (U : Set Operators.R3) (r : ℝ) (j : ℕ) :
    CCAL54.scalarTransport j '' (Operators.scalar ''
      (CCAL67.labelledForm (.container (CCAL.pointEquiv ⁻¹' U)) r j :
        Set (HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j))) =
      Operators.scalar '' BHYP.euclideanFormDomain (Direction j)
        (Operators.containerAllowed j U r) := by
  ext f
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨coordinateJet U j u, (coordinateJet_domain U r j u).mp hu, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Operators.scalar ((coordinateJet U j).symm v),
      ⟨(coordinateJet U j).symm v, ?_, rfl⟩, ?_⟩
    · apply (coordinateJet_domain U r j _).mpr
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv
    · rw [← coordinateJet_scalar, ContinuousLinearEquiv.apply_symm_apply]

theorem coordinateJet_energy (U : Set Operators.R3) (j : ℕ) (W : Point → ℝ)
    (u : HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j) :
    BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1)
        (CCAL67.flatPotential j W) (coordinateJet U j u) =
      CCAL67.labelledEnergy (.container (CCAL.pointEquiv ⁻¹' U)) j W u := by
  have he : (∫ Z, CCAL67.flatPotential j W Z *
      ‖Operators.scalar (coordinateJet U j u) Z‖ ^ 2 ∂Operators.ambientLaw j) =
      -potential W (jetEquiv (.container (CCAL.pointEquiv ⁻¹' U)) j u) := by
    calc
      _ = ∫ Z, -particleSum W ((CCAL54.ambientEquiv j).symm Z) *
          ‖Operators.scalar u ((CCAL54.ambientEquiv j).symm Z)‖ ^ 2
            ∂Operators.ambientLaw j := by
        apply integral_congr_ae
        filter_upwards [CFIX.scalarTransport_rep j (Operators.scalar u)] with Z hZ
        rw [coordinateJet_scalar, hZ]
        rfl
      _ = ∫ X, -particleSum W X * ‖Operators.scalar u X‖ ^ 2
          ∂configLaw (.container univ) j := by
        rw [← (CCAL54.ambient_symm_preserving j).map_eq]
        symm
        apply integral_map_equiv (CCAL54.ambientEquiv j).symm.toHomeomorph.toMeasurableEquiv
      _ = _ := by simp only [neg_mul, integral_neg]; rfl
  change (∑ p, 1 * ‖Operators.gradient (coordinateJet U j u) p‖ ^ 2) + _ = _
  simp only [one_mul]
  change Operators.kinetic (CCAL54.jetTransport j (jetEquiv (.container (CCAL.pointEquiv ⁻¹' U)) j u)) + _ = _
  have hk := CCAL54.jetTransport_kinetic j
    (jetEquiv (.container (CCAL.pointEquiv ⁻¹' U)) j u)
  change Operators.kinetic (coordinateJet U j u) =
    kinetic (jetEquiv (.container (CCAL.pointEquiv ⁻¹' U)) j u) at hk
  change Operators.kinetic (coordinateJet U j u) +
    (∫ Z, CCAL67.flatPotential j W Z * ‖Operators.scalar (coordinateJet U j u) Z‖ ^ 2
      ∂Operators.ambientLaw j) = _
  rw [hk, he]
  exact (sub_eq_add_neg _ _).symm

theorem nativeKernelEnergy (h : BHYP.FeynmanKacStatement)
    (U : Set Operators.R3) (hU : IsOpen U) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (hW : boundedField W) :
    ∃ M : ℝ, 0 ≤ M ∧ BHYP.KernelEnergyStatement
      (configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j)
      (CCAL67.labelledForm (.container (CCAL.pointEquiv ⁻¹' U)) r j :
        Set (HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j))
      (CCAL67.labelledEnergy (.container (CCAL.pointEquiv ⁻¹' U)) j W)
      (fun t X Y => (CCAL67.rawKernel U r j W t.val X Y : ℂ)) M := by
  let g : Geometry := .container (CCAL.pointEquiv ⁻¹' U)
  let : SigmaFinite (pointLaw g) := THW018.pointLaw_sigmaFinite g
  let : SigmaFinite (configLaw g j) := by unfold configLaw; infer_instance
  obtain ⟨M, hM0, hM⟩ := CCAL67.flatPotential_bound j W hW
  refine ⟨M, hM0, ?_⟩
  apply CRM08.kernelEnergy_transport (configLaw g j) (BHYP.euclideanLaw (Direction j))
    (CCAL67.labelledForm g r j : Set (HilbertJet g j))
    (BHYP.euclideanFormDomain (Direction j) (Operators.containerAllowed j U r))
    (CCAL67.labelledEnergy g j W)
    (BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1) (CCAL67.flatPotential j W))
    (fun t X Y => (CCAL67.rawKernel U r j W t.val X Y : ℂ))
    (BHYP.euclideanKernel (Direction j) (fun _ => 1)
      (Operators.containerAllowed j U r) (CCAL67.flatPotential j W))
    M (CCAL54.scalarTransport j) (coordinateJet_images U r j)
  · intro u hu
    exact ⟨coordinateJet U j u, (coordinateJet_domain U r j u).mp hu,
      coordinateJet_scalar U j u, coordinateJet_energy U j W u⟩
  · intro t f v hi
    refine CRM08.kernelPair_transport (configLaw g j) (BHYP.euclideanLaw (Direction j))
      (CCAL54.ambientEquiv j) (CCAL54.ambient_preserving j)
      (CCAL54.scalarTransport j) ?_ _ _ ?_ f v hi
    · intro a
      have hp := (CCAL54.ambient_preserving j).quasiMeasurePreserving.ae_eq_comp
        (CFIX.scalarTransport_rep j a)
      filter_upwards [hp] with X hX
      exact hX
    · intro X Y
      simp only [CCAL67.rawKernel, dif_pos t.property]
      rfl
  · exact h.1 (Direction j) (fun _ => 1) (fun _ => zero_lt_one)
      (Operators.containerAllowed j U r) (Operators.containerGeometry j U r hU).1
      (CCAL67.flatPotential j W) (CCAL67.flatPotential_measurable j W hW) M hM0 hM

end SFLean.Full.W.CFIX02
