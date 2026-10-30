module

public import SFLean.W.FOX003.KernelBounds

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX003
open SFLean.Full.Operators SFLean.Full.Operators.Fix

attribute [local irreducible] containerKernelMass Defs.Paths.euclideanBridge

def startToAmbient (N : ℕ) : Defs.Paths.Start N →L[ℝ] Ambient N where
  toFun X := WithLp.toLp 2 (fun d => X d.1 d.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

theorem startToAmbient_configurationStart (N : ℕ) (X : Ambient N) :
    startToAmbient N (configurationStart X) = X := rfl

theorem containerAllowed_bounded (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : Bornology.IsBounded U) : Bornology.IsBounded (containerAllowed N U a) := by
  have hpi : Bornology.IsBounded (pi univ (fun _ : Fin N => U)) :=
    Bornology.IsBounded.pi (fun _ => hU)
  apply ((startToAmbient N).lipschitzWith.isBounded_image hpi).subset
  intro X hX
  refine ⟨configurationStart X, ?_, startToAmbient_configurationStart N X⟩
  intro i _
  exact hX.1 i

theorem containerAllowed_open (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U) :
    IsOpen (containerAllowed N U a) := by
  have heq : containerAllowed N U a =
      configurationStart ⁻¹' Defs.Paths.containerAllowed N unitLength a U := by
    ext X
    exact (configurationStart_allowed_iff N U a X).symm
  rw [heq]
  exact (SFLean.Full.W.PATH013.isOpen_containerAllowed N unitLength a U hU).preimage
    (continuous_configurationStart N)

theorem containerAllowed_mass_lt_top (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : Bornology.IsBounded U) : ambientLaw N (containerAllowed N U a) < ⊤ := by
  let : IsFiniteMeasureOnCompacts (ambientLaw N) := by
    unfold ambientLaw
    infer_instance
  exact (containerAllowed_bounded N U a hU).measure_lt_top

theorem containerKernelMass_diagonal_measurable (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (β : Defs.Paths.Duration) :
    Measurable (fun X => containerKernelMass N U a β X X) :=
  (containerKernelMass_measurable N U a hU β).comp (measurable_id.prodMk measurable_id)

theorem containerKernelMass_diagonal_integral_le (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (β : Defs.Paths.Duration) :
    (∫⁻ X, containerKernelMass N U a β X X ∂ambientLaw N) ≤
      Defs.Paths.endpointWeight N β 0 0 * ambientLaw N (containerAllowed N U a) := by
  have hs := (containerAllowed_open N U a hU).measurableSet
  calc
    _ ≤ ∫⁻ X, (containerAllowed N U a).indicator
        (fun _ => Defs.Paths.endpointWeight N β 0 0) X ∂ambientLaw N := by
      apply lintegral_mono
      intro X
      change containerKernelMass N U a β X X ≤ _
      by_cases hX : X ∈ containerAllowed N U a
      · rw [indicator_of_mem hX]
        exact containerKernelMass_le_diagonal N U a β X X
      · rw [indicator_of_notMem hX]
        exact le_of_eq (containerKernelMass_zero_left N U a β X X hX)
    _ = _ := by
      rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ]

theorem containerKernelMass_diagonal_integral_ne_top (N : ℕ) (U : Set R3) (a : ℝ)
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U) (β : Defs.Paths.Duration) :
    (∫⁻ X, containerKernelMass N U a β X X ∂ambientLaw N) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (SFLean.Full.W.PATH019.endpointWeight_ne_top N β 0 0)
      (containerAllowed_mass_lt_top N U a hbounded).ne)
    (containerKernelMass_diagonal_integral_le N U a hopen β)

theorem containerKernelMass_diagonal_toReal_integrable (N : ℕ) (U : Set R3) (a : ℝ)
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U) (β : Defs.Paths.Duration) :
    Integrable (fun X => (containerKernelMass N U a β X X).toReal) (ambientLaw N) :=
  (integrable_toReal_iff (containerKernelMass_diagonal_measurable N U a hopen β).aemeasurable
    (ae_of_all _ fun X => containerKernelMass_ne_top N U a β X X)).mpr
      (containerKernelMass_diagonal_integral_ne_top N U a hopen hbounded β)

theorem containerKernel_diagonal_integrable (N : ℕ) (U : Set R3) (a : ℝ)
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U) (β : Defs.Paths.Duration) :
    Integrable (fun X => containerKernel N U a β.val X X) (ambientLaw N) := by
  simpa [containerKernel, β.property] using
    (containerKernelMass_diagonal_toReal_integrable N U a hopen hbounded β).ofReal (𝕜 := ℂ)

theorem containerKernel_diagonal_integral (N : ℕ) (U : Set R3) (a : ℝ)
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U) (β : Defs.Paths.Duration) :
    (∫⁻ X, containerKernelMass N U a β X X ∂ambientLaw N) ≠ ⊤ ∧
      (∫ X, containerKernel N U a β.val X X ∂ambientLaw N) =
        ((∫⁻ X, containerKernelMass N U a β X X ∂ambientLaw N).toReal : ℂ) := by
  refine ⟨containerKernelMass_diagonal_integral_ne_top N U a hopen hbounded β, ?_⟩
  simp only [containerKernel, dite_eq_left β.property]
  rw [integral_complex_ofReal, integral_toReal
    (containerKernelMass_diagonal_measurable N U a hopen β).aemeasurable
    (ae_of_all _ fun X => lt_top_iff_ne_top.mpr (containerKernelMass_ne_top N U a β X X))]

end SFLean.Full.W.FOX003
