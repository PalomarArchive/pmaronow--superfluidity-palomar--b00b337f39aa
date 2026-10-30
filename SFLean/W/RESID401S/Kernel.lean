module

public import SFLean.W.RESID301.Kernel
public import SFLean.W.CFD04.Core

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID401S
open Operators Contrib Contrib.CFD Thermal.Energy

def coordinateKernel (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ) :=
  BHYP.euclideanKernel (Thermal.Energy.Direction J) (fun _ => 1)
    (CFD23.coordinateDomain q (radius (energy q)) J)
    (CFD23.coordinateField J (fieldOnCell W))

theorem coordinateDomain_eq (q : SUPC.Job) (J : ℕ) :
    CFD23.coordinateDomain q (radius (energy q)) J =
      containerAllowed J (SUPC.region q) (radius (energy q)) := by
  ext X
  exact CFD04.coordinates_allowed (SUPC.region q) J (radius (energy q)) X

theorem coordinateKernel_eq_field (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Ambient J) :
    coordinateKernel q J W t X Y =
      ((Thermal.Slab.fieldKernel (physical (energy q)).geometry J
        (radius (energy q)) t.val W
        (configEquiv J (CFD04.coordinates J X))
        (configEquiv J (CFD04.coordinates J Y))).toReal : ℂ) := by
  convert congrArg (fun x : ℝ => (x : ℂ))
    (RESID301.coordinate_kernel_toReal q hp J W hW t
      (CFD04.coordinates J X) (CFD04.coordinates J Y)) using 1; rfl

theorem coordinateKernel_measurable (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) :
    Measurable (Function.uncurry (coordinateKernel q J W t)) := by
  have hm : Measurable (fun z : Ambient J × Ambient J =>
      (configEquiv J (CFD04.coordinates J z.1),
        configEquiv J (CFD04.coordinates J z.2))) :=
    (((configEquiv J).measurable.comp (CFD04.coordinateEquiv J).measurable).comp
      measurable_fst).prodMk
      (((configEquiv J).measurable.comp (CFD04.coordinateEquiv J).measurable).comp
        measurable_snd)
  have hm' := (Complex.measurable_ofReal.comp
    (AFD08.measurable_fieldKernel (physical (energy q)).geometry J
      (radius (energy q)) t.val (CFD08.physical_region_open q hp)
      W hW.1 hW.2.1).ennreal_toReal).comp hm
  convert hm' using 1
  funext z
  exact coordinateKernel_eq_field q hp J W hW t z.1 z.2

theorem coordinateKernel_bound (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y, ‖coordinateKernel q J W t X Y‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := CFD08.fieldKernel_container_bound
    (pointEquiv.symm ⁻¹' (pointEquiv ⁻¹' SUPC.region q)) J
    (radius (energy q)) t.val t.property.le W hW.2.1
  refine ⟨B, hB, fun X Y => ?_⟩
  rw [coordinateKernel_eq_field q hp J W hW]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb _ _)).trans_eq
    (ENNReal.toReal_ofReal hB.le)

theorem coordinateKernel_reverse (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Ambient J) :
    coordinateKernel q J W t X Y = coordinateKernel q J W t Y X := by
  rw [coordinateKernel_eq_field q hp J W hW, coordinateKernel_eq_field q hp J W hW]
  congr 2
  exact (CFD09.containerField_eq J _ (CFD08.physical_region_open q hp)
      (radius (energy q)) t W _ _).symm.trans
    ((CFD09.containerField_reverse J _ (CFD08.physical_region_open q hp)
      (radius (energy q)) t W hW.1 hW.2.1 _ _).trans
      (CFD09.containerField_eq J _ (CFD08.physical_region_open q hp)
        (radius (energy q)) t W _ _))

theorem coordinateKernel_covariant (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (σ : Equiv.Perm (Fin J)) (X Y : Ambient J) :
    coordinateKernel q J W t (ambientPermute σ X) (ambientPermute σ Y) =
      coordinateKernel q J W t X Y := by
  rw [coordinateKernel_eq_field q hp J W hW, coordinateKernel_eq_field q hp J W hW]
  have h := CFD09.containerField_permute J
    (pointEquiv.symm ⁻¹' (pointEquiv ⁻¹' SUPC.region q))
    (CFD08.physical_region_open q hp) (radius (energy q)) t W hW.1 hW.2.1
    (configEquiv J (CFD04.coordinates J X)) (configEquiv J (CFD04.coordinates J Y)) σ
  have he (A B : Defs.Paths.Start J) := CFD09.containerField_eq J
    (pointEquiv.symm ⁻¹' (pointEquiv ⁻¹' SUPC.region q))
    (CFD08.physical_region_open q hp) (radius (energy q)) t W A B
  exact congrArg (fun z : ℝ≥0∞ => (z.toReal : ℂ))
    ((he (fun i => configEquiv J (CFD04.coordinates J X) (σ i))
      (fun i => configEquiv J (CFD04.coordinates J Y) (σ i))).symm.trans
      (h.trans (he _ _)))

theorem coordinateKernel_zero_right (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Ambient J)
    (hY : Y ∉ containerAllowed J (SUPC.region q) (radius (energy q))) :
    coordinateKernel q J W t X Y = 0 := by
  rw [coordinateKernel_eq_field q hp J W hW]
  have hz := AFD08.fieldKernel_zero_right (physical (energy q)).geometry J
    (radius (energy q)) t.val W
    (configEquiv J (CFD04.coordinates J X)) (configEquiv J (CFD04.coordinates J Y))
    (fun h => hY ((CFD04.coordinates_allowed _ _ _ _).mp
      ((CFD08.allowed_configEquiv q J _).mp (by simpa only [CFD08.physical_radius] using h))))
  rw [hz, ENNReal.toReal_zero, Complex.ofReal_zero]

theorem coordinateKernel_zero_left (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Ambient J)
    (hX : X ∉ containerAllowed J (SUPC.region q) (radius (energy q))) :
    coordinateKernel q J W t X Y = 0 := by
  rw [coordinateKernel_reverse q hp J W hW t X Y]
  exact coordinateKernel_zero_right q hp J W hW t Y X hX

end SFLean.Full.W.RESID401S
