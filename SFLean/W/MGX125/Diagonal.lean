module

public import SFLean.W.MGX125.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX125

open SFLean.Full.Defs SFLean.Full.Magnetic
open SFLean.Full.W.PATH011

attribute [local irreducible] Paths.euclideanBridge

theorem bridge_survival_reverse (g : Gas) (hg : ValidGas g) (t : Duration)
    (X Y : Paths.Start g.N) :
    Paths.euclideanBridge g.N t X Y (Paths.containerSurvives g.N g.L g.exclusion g.shape) =
      Paths.euclideanBridge g.N t Y X (Paths.containerSurvives g.N g.L g.exclusion g.shape) := by
  have hw : Paths.endpointWeight g.N t X Y = Paths.endpointWeight g.N t Y X := by
    unfold Paths.endpointWeight
    apply Finset.prod_congr rfl
    intro i _
    simp only [Paths.heatDensity, norm_sub_rev]
  have hE : MeasurableSet (affinePaths g.N t Y X ⁻¹'
      Paths.containerSurvives g.N g.L g.exclusion g.shape) :=
    (survival_measurable g hg).preimage (continuous_affinePaths g.N t Y X).measurable
  unfold Paths.euclideanBridge
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, hw,
    normalized_bridge_coordinates, normalized_bridge_coordinates,
    Measure.map_apply (continuous_affinePaths g.N t X Y).measurable (survival_measurable g hg),
    Measure.map_apply (continuous_affinePaths g.N t Y X).measurable (survival_measurable g hg)]
  congr 1
  rw [← (reverseCoordinates_preserving g.N).measure_preimage hE.nullMeasurableSet]
  have he (b : BridgeCoordinates g.N) (u : Paths.Time) :
      affinePaths g.N t Y X (reverseCoordinates g.N b) u =
        affinePaths g.N t X Y b (OAI.HardSphere.Wiener.reverseTime u) := by
    ext i c
    change Y i c + u.val * (X i c - Y i c) +
      Real.sqrt (2 * t.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime u) =
        X i c + (1 - u.val) * (Y i c - X i c) +
          Real.sqrt (2 * t.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime u)
    ring
  congr 1
  ext b
  change (∀ u, affinePaths g.N t X Y b u ∈ _) ↔
    ∀ u, affinePaths g.N t Y X (reverseCoordinates g.N b) u ∈ _
  simp_rw [he]
  constructor
  · intro h u
    exact h _
  · intro h u
    simpa only [OAI.HardSphere.Wiener.reverseTime_reverse] using
      h (OAI.HardSphere.Wiener.reverseTime u)

theorem kernelMass_symm (g : Gas) (hg : ValidGas g) (t : Duration)
    (X Y : Paths.Start g.N) : kernelMass g t X Y = kernelMass g t Y X := by
  unfold kernelMass
  congr 1
  calc
    _ = ∑ σ : Equiv.Perm (Fin g.N),
        Paths.euclideanBridge g.N t Y (fun i => X (σ.symm i))
          (Paths.containerSurvives g.N g.L g.exclusion g.shape) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [bridge_survival_reverse g hg]
      simpa only [Equiv.symm_symm] using
        (SFLean.Full.W.SLW041.container_killed_permute_first
          g.N g.L g.exclusion g.shape hg.2.2.1 t Y X σ.symm).symm
    _ = _ := by
      simpa only [Equiv.inv_apply, Equiv.Perm.inv_def] using
        (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin g.N)))
          (fun σ => Paths.euclideanBridge g.N t Y (fun i => X (σ i))
            (Paths.containerSurvives g.N g.L g.exclusion g.shape)))

theorem half_add (t : Duration) :
    Paths.addDuration (Paths.halfDuration t) (Paths.halfDuration t) = t := by
  apply Subtype.ext
  change t.val / 2 + t.val / 2 = t.val
  ring

theorem complex_kernel_composition (g : Gas) (hg : ValidGas g) (s t : Duration)
    (X Z : Paths.Start g.N) :
    (∫ Y in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      containerSymKernel g 0 0 false s X Y * containerSymKernel g 0 0 false t Y Z
        ∂Paths.configurationLebesgue g.N) =
      containerSymKernel g 0 0 false (Paths.addDuration s t) X Z := by
  simp_rw [containerSymKernel_zero g hg, ← Complex.ofReal_mul, ← ENNReal.toReal_mul]
  rw [integral_complex_ofReal]
  congr 1
  rw [integral_toReal]
  · rw [kernelMass_composition g hg]
  · exact (((kernelMass_measurable g hg s).of_uncurry_left).mul
      ((kernelMass_measurable g hg t).of_uncurry_right)).aemeasurable
  · exact Filter.Eventually.of_forall fun Y => lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (kernelMass_ne_top _ _ _ _) (kernelMass_ne_top _ _ _ _))

theorem diagonal_factorization (g : Gas) (hg : ValidGas g) (t : Duration)
    (X : Paths.Start g.N) :
    (containerSymKernel g 0 0 false t X X).re =
      ∫ Y in Paths.containerAllowed g.N g.L g.exclusion g.shape,
        (kernelMass g (Paths.halfDuration t) X Y).toReal ^ 2
          ∂Paths.configurationLebesgue g.N := by
  rw [containerSymKernel_zero g hg, Complex.ofReal_re]
  have hcomp := kernelMass_composition g hg (Paths.halfDuration t) (Paths.halfDuration t) X X
  rw [half_add] at hcomp
  rw [← hcomp]
  have hm : Measurable (fun Y => kernelMass g (Paths.halfDuration t) X Y *
      kernelMass g (Paths.halfDuration t) Y X) :=
    ((kernelMass_measurable g hg _).of_uncurry_left).mul
      ((kernelMass_measurable g hg _).of_uncurry_right)
  rw [← integral_toReal hm.aemeasurable
    (Filter.Eventually.of_forall fun Y => lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (kernelMass_ne_top _ _ _ _) (kernelMass_ne_top _ _ _ _)))]
  apply integral_congr_ae
  filter_upwards [] with Y
  rw [ENNReal.toReal_mul, kernelMass_symm g hg _ Y X, sq]

end SFLean.Full.W.MGX125
