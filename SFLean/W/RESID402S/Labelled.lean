module

public import SFLean.W.RESID402S.Coordinates
public import SFLean.W.RESID402S.Projections
public import SFLean.W.RESID315.BoundedAction
public import SFLean.W.RESID302.Regularity
public import SFLean.W.RESID304.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID402S
open Thermal.Energy Contrib Contrib.RESID303

def labelledKernel (q : SUPC.Job) (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (X Y : Config j) : ℂ := (CFD23.containerFieldKernel q).labelled r j W t X Y

theorem hilbert_labelled_eq (U : Set Point) (r : ℝ) (j : ℕ) :
    hilbertDomain (labelledForm (.container U) r j) = CRM.labelledJets U r j := by
  ext u
  constructor
  · intro hu
    refine ⟨THW007.jetEquiv (.container U) j u, hu, ?_⟩
    ext p
    cases p <;> rfl
  · rintro ⟨u, hu, rfl⟩
    exact hu

/-- Absolute labelled pairings determine the action on the exact supported carrier. -/
theorem labelled_action_of_pairings (q : SUPC.Job)
    (hp : parametersValid (CFD.energy q)) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (hW : boundedField W)
    (P : ℝ → energyCarrier (labelledForm (CFD.energy q).geometry r j) →L[ℂ]
      energyCarrier (labelledForm (CFD.energy q).geometry r j))
    (hpair : ∀ t, 0 < t →
      ∀ f g : energyCarrier (labelledForm (CFD.energy q).geometry r j),
        Integrable (BHYP.kernelPair (configLaw (CFD.energy q).geometry j)
          (labelledKernel q r j W t) f g)
          ((configLaw (CFD.energy q).geometry j).prod (configLaw (CFD.energy q).geometry j)) ∧
        inner ℂ g (P t f) = ∫ z,
          BHYP.kernelPair (configLaw (CFD.energy q).geometry j)
            (labelledKernel q r j W t) f g z
              ∂((configLaw (CFD.energy q).geometry j).prod
                (configLaw (CFD.energy q).geometry j)))
    (t : ℝ) (ht : 0 < t)
    (f : energyCarrier (labelledForm (CFD.energy q).geometry r j)) :
    ∀ᵐ X ∂configLaw (CFD.energy q).geometry j,
      ((P t f : energyCarrier (labelledForm (CFD.energy q).geometry r j)) :
        Scalar (CFD.energy q).geometry j) X =
        ∫ Y, labelledKernel q r j W t X Y * (f : Scalar (CFD.energy q).geometry j) Y
          ∂configLaw (CFD.energy q).geometry j := by
  let μ := configLaw (CFD.energy q).geometry j
  let := THW079.configLaw_sigmaFinite (CFD.energy q).geometry j
  let A := allowed (CFD.energy q).geometry r j univ
  let k := labelledKernel q r j W t
  have hA : MeasurableSet A := (THW018.allowed_isOpen _ hp.1 r j).measurableSet
  have hfin : μ A ≠ ⊤ := CCAL67.allowed_measure_ne_top _ hp.1 r j
  have hk : Measurable (Function.uncurry k) :=
    (RESID302.labelled_measurable q hp r j W hW t).complex_ofReal
  obtain ⟨C, _, hC⟩ := RESID302.labelled_bound q hp r j W hW t ht
  have hright (X Y : Config j) (hY : Y ∉ A) : k X Y = 0 := by
    simp only [k, labelledKernel, RESID302.labelled_zero_right q r j W t X Y hY,
      Complex.ofReal_zero]
  have hleft (X Y : Config j) (hX : X ∉ A) : k X Y = 0 := by
    change ((CFD23.containerFieldKernel q).labelled r j W t X Y : ℂ) = 0
    rw [RESID304.containerKernel_symmetric q hp r j W hW t X Y]
    exact hright Y X hX
  let ha := RESID315.supported_kernel_action_memLp μ A hA hfin k hk C hC hleft hright
    (f : Scalar (CFD.energy q).geometry j)
  let a : Scalar (CFD.energy q).geometry j := ha.toLp _
  have hmem : a ∈ energyCarrier (labelledForm (CFD.energy q).geometry r j) := by
    apply THW018.container_labelled_density _ hp.1 r j
    filter_upwards [ha.coeFn_toLp] with X hX
    intro hout
    rw [hX]
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun Y => by
      change k X Y * (f : Scalar (CFD.energy q).geometry j) Y = 0
      rw [hleft X Y hout, zero_mul]
  have he : (⟨a, hmem⟩ : energyCarrier (labelledForm (CFD.energy q).geometry r j)) = P t f := by
    apply ext_inner_left ℂ
    intro g
    obtain ⟨hi, hv⟩ := hpair t ht f g
    exact (RESID315.supported_kernel_action_pairing μ A hA hfin k hk C hC
      hleft hright f g hi).trans hv.symm
  have he' : a = (P t f : Scalar (CFD.energy q).geometry j) := congrArg Subtype.val he
  rw [← he']
  exact ha.coeFn_toLp

/-- H-FK now acts on the labelled native carrier for every bounded field. -/
theorem labelled_family (hfk : BHYP.FeynmanKacStatement) (q : SUPC.Job)
    (hp : parametersValid (CFD.energy q)) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    ∃ (M : ℝ) (P : ℝ →
        energyCarrier (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j) →L[ℂ]
        energyCarrier (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j)),
      0 ≤ M ∧ FormEnergyFamily
        (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j) W P M ∧
      ∀ t, 0 < t → ∀ f,
        ∀ᵐ X ∂configLaw (CFD.energy q).geometry j,
          ((P t f : energyCarrier
            (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j)) :
              Scalar (CFD.energy q).geometry j) X =
            ∫ Y, labelledKernel q (radius (CFD.energy q)) j W t X Y *
              (f : Scalar (CFD.energy q).geometry j) Y
                ∂configLaw (CFD.energy q).geometry j := by
  obtain ⟨M, hM, hcoord⟩ := CFD23.coordinateKernel_energy hfk q hp (radius (CFD.energy q)) j W hW
  have he := labelled_energy q j W hW M hcoord
  rw [← hilbert_labelled_eq] at he
  obtain ⟨P, hP, hpair⟩ := family_of_kernelEnergy _ W _ M he
  exact ⟨M, P, hM, hP, labelled_action_of_pairings q hp _ j W hW P hpair⟩

end SFLean.Full.W.RESID402S
