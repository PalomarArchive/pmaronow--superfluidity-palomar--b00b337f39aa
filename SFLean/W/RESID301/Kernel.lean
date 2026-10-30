module

public import SFLean.W.RESID301.Bridge
public import SFLean.Full.Contrib.RESID301.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID301
open Contrib Contrib.CFD Contrib.RESID301 Thermal.Energy

theorem coordinate_kernel_toReal (q : SUPC.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Config J) :
    (BHYP.euclideanKernel (Direction J) (fun _ => 1)
      (CFD23.coordinateDomain q (radius (energy q)) J)
      (CFD23.coordinateField J (fieldOnCell W)) t
      (DEDUP01.configAmbient J X) (DEDUP01.configAmbient J Y)).re =
    (Thermal.Slab.fieldKernel (physical (energy q)).geometry J
      (radius (energy q)) t.val W (configEquiv J X) (configEquiv J Y)).toReal := by
  rw [← coordinate_kernel_ofReal q hp J W hW t X Y]
  apply (ENNReal.toReal_ofReal _).symm
  have hn := CFD23.containerFieldKernel_nonneg q (radius (energy q)) J
    (fieldOnCell W) t.val X Y
  rw [CFD23.containerFieldKernel_eq q (radius (energy q)) J (fieldOnCell W)
    t.val t.property X Y] at hn
  exact hn

theorem halfWeight_eq_coordinate (q : SUPC.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (X Y : Config J) :
    ((halfWeight (energy q) J W X Y).toReal : ℂ) =
      averagedCoordinateKernel q J W
        ⟨(energy q).T⁻¹/2, div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)⟩ X Y := by
  let t : Defs.Paths.Duration :=
    ⟨(energy q).T⁻¹/2, div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)⟩
  obtain ⟨B, _, hb⟩ := CFD08.fieldKernel_container_bound
    (pointEquiv.symm ⁻¹' (pointEquiv ⁻¹' SUPC.region q)) J
    (radius (energy q)) t.val t.property.le W hW.2.1
  have hfin (π : Equiv.Perm (Fin J)) :
      Thermal.Slab.fieldKernel (physical (energy q)).geometry J
        (radius (energy q)) t.val W (configEquiv J X)
          (fun i => configEquiv J Y (π i)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb _ _)
  unfold halfWeight averagedCoordinateKernel
  rw [CFD08.physical_radius]
  change (((J.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin J),
    Thermal.Slab.fieldKernel (physical (energy q)).geometry J
      (radius (energy q)) t.val W (configEquiv J X)
        (fun i => configEquiv J Y (π i))).toReal : ℂ) = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun π _ => hfin π)]
  congr 2
  apply Finset.sum_congr rfl
  intro π _
  exact (coordinate_kernel_toReal q hp J W hW t X (fun i => Y (π i))).symm

end SFLean.Full.W.RESID301
