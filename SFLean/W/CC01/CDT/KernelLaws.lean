module

public import SFLean.W.F2OP008.Integrability
public import SFLean.W.F2OP008.Transport
public import SFLean.W.FOX006.ContainerMass
public import SFLean.W.SLW039.KernelSymmetry
public import SFLean.W.SLW041.Composition

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CDT

attribute [local irreducible] Paths.euclideanBridge

theorem configurationStart_permute {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : Ambient N) :
    Fix2.OP.configurationStart (ambientPermute σ X) =
      fun i => Fix2.OP.configurationStart X (σ i) := rfl

theorem slab_mass_eq (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) :
    Slabs.kernelMass (Slabs.containerGas N Fix2.OP.unitLength a U 0) β
      (Fix2.OP.configurationStart X, Fix2.OP.configurationStart Y) =
        Fix2.OP.containerKernelMass N U a β X Y := by
  rw [SLW041.kernelMass_eq]
  rfl

theorem mass_symmetry (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (X Y : Ambient N) :
    Fix2.OP.containerKernelMass N U a β X Y =
      Fix2.OP.containerKernelMass N U a β Y X := by
  rw [← slab_mass_eq, ← slab_mass_eq]
  exact (SLW039.kernelMass_symmetries (Slabs.containerGas N Fix2.OP.unitLength a U 0) β
    (SLW039.euclideanBridge_survives_reverse N Fix2.OP.unitLength a U hU β)
    (SLW039.euclideanBridge_survives_permute N Fix2.OP.unitLength a U hU β)
    _ _ (Equiv.refl _)).1

theorem mass_permute_right (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (σ : Equiv.Perm (Fin N)) (X Y : Ambient N) :
    Fix2.OP.containerKernelMass N U a β X (ambientPermute σ Y) =
      Fix2.OP.containerKernelMass N U a β X Y := by
  rw [← slab_mass_eq, ← slab_mass_eq]
  rw [configurationStart_permute]
  exact (SLW039.kernelMass_symmetries (Slabs.containerGas N Fix2.OP.unitLength a U 0) β
    (SLW039.euclideanBridge_survives_reverse N Fix2.OP.unitLength a U hU β)
    (SLW039.euclideanBridge_survives_permute N Fix2.OP.unitLength a U hU β)
    _ _ σ).2

theorem mass_zero_left (N : ℕ) (U : Set R3) (a : ℝ) (β : Paths.Duration)
    (X Y : Ambient N) (hX : X ∉ containerAllowed N U a) :
    Fix2.OP.containerKernelMass N U a β X Y = 0 := by
  have hx : Fix2.OP.configurationStart X ∉
      Paths.containerAllowed N Fix2.OP.unitLength a U := by
    simpa only [F2OP008.configurationStart_allowed] using hX
  simp only [Fix2.OP.containerKernelMass,
    FOX006.containerBridge_zero_outside N Fix2.OP.unitLength a U β _ _ hx,
    Finset.sum_const_zero, mul_zero]

theorem mass_zero_right (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (X Y : Ambient N) (hY : Y ∉ containerAllowed N U a) :
    Fix2.OP.containerKernelMass N U a β X Y = 0 := by
  rw [mass_symmetry N U a hU]
  exact mass_zero_left N U a β Y X hY

theorem kernel_symmetry (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (t : ℝ) (X Y : Ambient N) :
    Fix2.OP.containerKernel N U a t X Y = Fix2.OP.containerKernel N U a t Y X := by
  by_cases ht : 0 < t
  · simp only [Fix2.OP.containerKernel, dite_eq_left ht, mass_symmetry N U a hU]
  · simp only [Fix2.OP.containerKernel, dite_eq_right ht]

theorem kernel_permute_right (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (t : ℝ) (σ : Equiv.Perm (Fin N)) (X Y : Ambient N) :
    Fix2.OP.containerKernel N U a t X (ambientPermute σ Y) =
      Fix2.OP.containerKernel N U a t X Y := by
  by_cases ht : 0 < t
  · simp only [Fix2.OP.containerKernel, dite_eq_left ht, mass_permute_right N U a hU]
  · simp only [Fix2.OP.containerKernel, dite_eq_right ht]

theorem kernel_permute_left (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (t : ℝ) (σ : Equiv.Perm (Fin N)) (X Y : Ambient N) :
    Fix2.OP.containerKernel N U a t (ambientPermute σ X) Y =
      Fix2.OP.containerKernel N U a t X Y := by
  rw [kernel_symmetry N U a hU, kernel_permute_right N U a hU,
    kernel_symmetry N U a hU t Y X]

theorem kernel_zero_left (N : ℕ) (U : Set R3) (a t : ℝ)
    (X Y : Ambient N) (hX : X ∉ containerAllowed N U a) :
    Fix2.OP.containerKernel N U a t X Y = 0 := by
  by_cases ht : 0 < t
  · simp only [Fix2.OP.containerKernel, dite_eq_left ht, mass_zero_left N U a _ X Y hX,
      ENNReal.toReal_zero, Complex.ofReal_zero]
  · simp only [Fix2.OP.containerKernel, dite_eq_right ht]

theorem kernel_zero_right (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (t : ℝ) (X Y : Ambient N) (hY : Y ∉ containerAllowed N U a) :
    Fix2.OP.containerKernel N U a t X Y = 0 := by
  rw [kernel_symmetry N U a hU]
  exact kernel_zero_left N U a t Y X hY

theorem kernel_star (N : ℕ) (U : Set R3) (a t : ℝ) (X Y : Ambient N) :
    star (Fix2.OP.containerKernel N U a t X Y) =
      Fix2.OP.containerKernel N U a t X Y := by
  unfold Fix2.OP.containerKernel
  split_ifs <;> simp

theorem mass_split (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (s t : Paths.Duration) (X Z : Ambient N) :
    (∫⁻ Y, Fix2.OP.containerKernelMass N U a s X Y *
      Fix2.OP.containerKernelMass N U a t Y Z ∂ambientLaw N) =
        Fix2.OP.containerKernelMass N U a (Paths.addDuration s t) X Z := by
  let G := Slabs.containerGas N Fix2.OP.unitLength a U 0
  let F (Y : Paths.Start N) :=
    Slabs.kernelMass G s (Fix2.OP.configurationStart X, Y) *
      Slabs.kernelMass G t (Y, Fix2.OP.configurationStart Z)
  have hF (Y : Paths.Start N) : F Y =
      Fix2.OP.containerKernelMass N U a s X (F2OP008.assembleConfiguration Y) *
        Fix2.OP.containerKernelMass N U a t (F2OP008.assembleConfiguration Y) Z := by
    rw [← slab_mass_eq, ← slab_mass_eq, F2OP008.configurationStart_assemble]
  have hm : Measurable F := by
    rw [show F = (fun Y =>
      Fix2.OP.containerKernelMass N U a s X (F2OP008.assembleConfiguration Y) *
        Fix2.OP.containerKernelMass N U a t (F2OP008.assembleConfiguration Y) Z) from funext hF]
    exact ((F2OP008.measurable_containerKernelMass N U a hU s).comp
      (measurable_const.prodMk (F2OP008.continuous_assembleConfiguration N).measurable)).mul
      ((F2OP008.measurable_containerKernelMass N U a hU t).comp
        ((F2OP008.continuous_assembleConfiguration N).measurable.prodMk measurable_const))
  have hs : Function.support F ⊆ Paths.containerAllowed N Fix2.OP.unitLength a U := by
    intro Y hY
    by_contra hout
    have hy : F2OP008.assembleConfiguration Y ∉ containerAllowed N U a := by
      simpa only [← F2OP008.configurationStart_allowed,
        F2OP008.configurationStart_assemble] using hout
    exact hY (by rw [hF, mass_zero_right N U a hU s _ _ hy, zero_mul])
  calc
    _ = ∫⁻ Y, F (Fix2.OP.configurationStart Y) ∂ambientLaw N := by
      apply lintegral_congr
      intro Y
      rw [hF, F2OP008.assemble_configurationStart]
    _ = ∫⁻ Y, F Y ∂Paths.configurationLebesgue N :=
      (F2OP008.configurationStart_measurePreserving N).lintegral_comp hm
    _ = ∫⁻ Y in Paths.containerAllowed N Fix2.OP.unitLength a U,
        F Y ∂Paths.configurationLebesgue N := (setLIntegral_eq_of_support_subset hs).symm
    _ = _ := (SLW041.container_kernel_composition N Fix2.OP.unitLength a U 0 hU s t
      (Fix2.OP.configurationStart X) (Fix2.OP.configurationStart Z)).trans
        (slab_mass_eq N U a _ X Z)

theorem diagonal_eq_half_square (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (β : Paths.Duration) (X : Ambient N) :
    Fix2.OP.containerKernelMass N U a β X X =
      ∫⁻ Y, Fix2.OP.containerKernelMass N U a (Paths.halfDuration β) X Y ^ 2
        ∂ambientLaw N := by
  have hh : Paths.addDuration (Paths.halfDuration β) (Paths.halfDuration β) = β := by
    apply Subtype.ext
    change β.val / 2 + β.val / 2 = β.val
    ring
  have hs := mass_split N U a hU (Paths.halfDuration β) (Paths.halfDuration β) X X
  rw [hh] at hs
  rw [← hs]
  apply lintegral_congr
  intro Y
  rw [mass_symmetry N U a hU _ Y X, pow_two]

end SFLean.Full.W.CC01.CDT
