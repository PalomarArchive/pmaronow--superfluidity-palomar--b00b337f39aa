module

public import SFLean.W.CRM06.Core
public import SFLean.W.CRM.FlatLaw
public import SFLean.W.CRM08.Semigroup
public import SFLean.W.CRM08.Kernel
public import SFLean.W.CFD23.Kernel
public import SFLean.W.THW007.Core
public import SFLean.W.THW005.FormPair

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID402S
open Thermal.Energy Contrib

def region (q : SUPC.Job) : Set Point := CFD.pointEquiv ⁻¹' SUPC.region q

theorem coordinateDomain_eq (q : SUPC.Job) (r : ℝ) (j : ℕ) :
    CFD23.coordinateDomain q r j = CRM.flatDomain (region q) r j := by
  ext Z
  constructor
  · intro hZ
    exact ⟨(DEDUP01.configAmbient j).symm Z, hZ,
      (DEDUP01.configAmbient j).apply_symm_apply Z⟩
  · rintro ⟨X, hX, rfl⟩
    exact hX

theorem field_value_transport (q : SUPC.Job) (j : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (u : Jet (.container (region q)) j) :
    BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1)
      (CFD23.coordinateField j W) (CRM06.jetEquiv CRM.FlatLawStatement_holds (region q) j u) =
      fieldEnergy W u := by
  let S := CRM06.scalarEquiv CRM.FlatLawStatement_holds (region q) j
  have hint : Integrable (fun X => -particleSum W X * ‖u.1 X‖ ^ 2)
      (configLaw (.container (region q)) j) := by
    apply (THW005.potential_integrable hW u).neg.congr
    exact Eventually.of_forall fun X => by
      change -(particleSum W X * ‖u.1 X‖ ^ 2) = -particleSum W X * ‖u.1 X‖ ^ 2
      ring
  have hflat : Integrable (fun Z => CFD23.coordinateField j W Z * ‖S u.1 Z‖ ^ 2)
      (BHYP.euclideanLaw (Direction j)) := by
    apply ((CRM06.flat_inverse_preserving CRM.FlatLawStatement_holds (region q) j).integrable_comp_of_integrable hint).congr
    filter_upwards [CRM06.scalarEquiv_ae CRM.FlatLawStatement_holds (region q) j u.1]
      with Z hZ
    rw [hZ]
    rfl
  have hi : (∫ Z, CFD23.coordinateField j W Z * ‖S u.1 Z‖ ^ 2
      ∂BHYP.euclideanLaw (Direction j)) =
      ∫ X, -particleSum W X * ‖u.1 X‖ ^ 2 ∂configLaw (.container (region q)) j := by
    rw [← (CRM.FlatLawStatement_holds (region q) j).integral_comp
      (CRM06.flatEquiv j).toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [CRM06.scalarEquiv_flat_ae CRM.FlatLawStatement_holds (region q) j u.1]
      with X hX
    rw [hX]
    rfl
  unfold BHYP.scalarForm fieldEnergy potential
  simp only [one_mul, CRM06.jetEquiv_gradient, LinearIsometryEquiv.norm_map]
  rw [show (∫ Z, CFD23.coordinateField j W Z *
      ‖Operators.scalar (CRM06.jetEquiv CRM.FlatLawStatement_holds (region q) j u) Z‖ ^ 2
      ∂BHYP.euclideanLaw (Direction j)) =
      ∫ X, -particleSum W X * ‖u.1 X‖ ^ 2 ∂configLaw (.container (region q)) j from hi]
  simp only [neg_mul, integral_neg, kinetic, sub_eq_add_neg]

/-- The full bounded-field coordinate dictionary, before either projection. -/
theorem labelled_energy (q : SUPC.Job) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (M : ℝ)
    (hcoord : BHYP.KernelEnergyStatement (BHYP.euclideanLaw (Direction j))
      (BHYP.euclideanFormDomain (Direction j)
        (CFD23.coordinateDomain q (radius (CFD.energy q)) j))
      (BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1)
        (CFD23.coordinateField j W))
      (BHYP.euclideanKernel (Direction j) (fun _ => 1)
        (CFD23.coordinateDomain q (radius (CFD.energy q)) j)
        (CFD23.coordinateField j W)) M) :
    BHYP.KernelEnergyStatement (configLaw (CFD.energy q).geometry j)
      (CRM.labelledJets (region q) (radius (CFD.energy q)) j)
      (fun u => fieldEnergy W (THW007.jetEquiv (CFD.energy q).geometry j u))
      (fun t X Y => ((CFD23.containerFieldKernel q).labelled
        (radius (CFD.energy q)) j W t.val X Y : ℂ)) M := by
  let U := region q
  let r := radius (CFD.energy q)
  let S := CRM06.scalarEquiv CRM.FlatLawStatement_holds U j
  let J := CRM06.jetEquiv CRM.FlatLawStatement_holds U j
  have hdomain := CRM06.formDomain_image CRM.FlatLawStatement_holds U r j
  have himages : S '' (Operators.scalar '' CRM.labelledJets U r j) =
      Operators.scalar '' BHYP.euclideanFormDomain (Direction j) (CRM.flatDomain U r j) := by
    rw [← hdomain]
    unfold CRM.labelledJets
    simp only [image_image]
    rfl
  have hform : ∀ v ∈ CRM.labelledJets U r j,
      ∃ w ∈ BHYP.euclideanFormDomain (Direction j) (CRM.flatDomain U r j),
        Operators.scalar w = S (Operators.scalar v) ∧
        BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1)
          (CFD23.coordinateField j W) w =
          fieldEnergy W (THW007.jetEquiv (CFD.energy q).geometry j v) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨J u, hdomain ▸ mem_image_of_mem J hu, rfl, field_value_transport q j W hW u⟩
  let := THW079.configLaw_sigmaFinite (.container U) j
  apply CRM08.kernelEnergy_transport (configLaw (.container U) j)
    (BHYP.euclideanLaw (Direction j)) (CRM.labelledJets U r j)
    (BHYP.euclideanFormDomain (Direction j) (CRM.flatDomain U r j))
    (fun u => fieldEnergy W (THW007.jetEquiv (.container U) j u))
    (BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1)
      (CFD23.coordinateField j W)) _
    (BHYP.euclideanKernel (Direction j) (fun _ => 1)
      (CRM.flatDomain U r j) (CFD23.coordinateField j W)) M S himages hform
  · intro t f g hint
    apply CRM08.kernelPair_transport _ _ (CRM.flatten j)
      (CRM.FlatLawStatement_holds U j) S
      (CRM06.scalarEquiv_flat_ae CRM.FlatLawStatement_holds U j)
      _ _ ?_ f g hint
    intro X Y
    rw [CFD23.containerFieldKernel_eq q r j W t.val t.property X Y]
    rw [coordinateDomain_eq]
    rfl
  · simpa only [coordinateDomain_eq] using hcoord

end SFLean.Full.W.RESID402S
