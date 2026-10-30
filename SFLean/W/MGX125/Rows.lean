module

public import SFLean.W.MGX125.Diagonal
public import SFLean.W.MGX125.Coordinates
public import SFLean.Full.Operators.Fix.Reuse.OPW046.HeatSeries
public import SFLean.W.OPW026.GibbsMultiplier

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX125

open SFLean.Full.Defs SFLean.Full.Magnetic

attribute [local irreducible] Paths.euclideanBridge

theorem ambientStart_startAmbient {N : ℕ} (X : Paths.Start N) :
    ambientStart (startAmbient X) = X := by ext i c; rfl

theorem startAmbient_ambientStart {N : ℕ} (X : Operators.Ambient N) :
    startAmbient (ambientStart X) = X := by ext d; rfl

theorem allowed_measurable (g : Gas) (hg : ValidGas g) :
    MeasurableSet (Paths.containerAllowed g.N g.L g.exclusion g.shape) :=
  (SFLean.Full.W.PATH013.isOpen_containerAllowed
    g.N g.L g.exclusion g.shape hg.2.2.1).measurableSet

theorem kernelMass_zero_outside (g : Gas) (t : Duration) (X Y : Paths.Start g.N)
    (hY : Y ∉ Paths.containerAllowed g.N g.L g.exclusion g.shape) :
    kernelMass g t X Y = 0 := by
  unfold kernelMass
  rw [Finset.sum_eq_zero, mul_zero]
  intro σ _
  apply SFLean.Full.W.SLW041.container_killed_zero_outside
  intro h
  apply hY
  exact (Set.ext_iff.mp (SFLean.Full.W.SLW041.containerAllowed_permutation_preimage
    g.N g.L g.exclusion g.shape σ) Y).mp h

theorem kernel_measurable (g : Gas) (hg : ValidGas g) (t : Duration) :
    Measurable (fun p : Paths.Start g.N × Paths.Start g.N =>
      containerSymKernel g 0 0 false t p.1 p.2) := by
  simp_rw [containerSymKernel_zero g hg]
  exact (kernelMass_measurable g hg t).ennreal_toReal.complex_ofReal

theorem kernel_row_memLp (g : Gas) (hg : ValidGas g) (t : Duration)
    (X : Paths.Start g.N) :
    MemLp (fun Y => containerSymKernel g 0 0 false t X Y) 2
      (Paths.configurationLebesgue g.N) := by
  let D := Paths.containerAllowed g.N g.L g.exclusion g.shape
  letI := allowed_finite g hg
  have hi : MemLp (fun Y => containerSymKernel g 0 0 false t X Y) 2
      ((Paths.configurationLebesgue g.N).restrict D) := by
    apply MemLp.of_bound (kernel_measurable g hg t).of_uncurry_left.aestronglyMeasurable
      (Paths.endpointWeight g.N t (0 : Paths.Start g.N) 0).toReal
    filter_upwards [] with Y
    rw [containerSymKernel_zero g hg, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (SFLean.Full.W.PATH019.endpointWeight_ne_top _ _ _ _)
      (kernelMass_le g t X Y)
  have he : D.indicator (fun Y => containerSymKernel g 0 0 false t X Y) =
      fun Y => containerSymKernel g 0 0 false t X Y := by
    apply Set.indicator_eq_self.mpr
    intro Y hY
    by_contra hD
    apply hY
    simp only [containerSymKernel_zero g hg, kernelMass_zero_outside g t X Y hD,
      ENNReal.toReal_zero, Complex.ofReal_zero]
  have h := (memLp_indicator_iff_restrict (allowed_measurable g hg)).mpr hi
  change MemLp (D.indicator (fun Y => containerSymKernel g 0 0 false t X Y)) 2
    (Paths.configurationLebesgue g.N) at h
  rwa [he] at h

theorem ambientStart_preserving (N : ℕ) :
    MeasurePreserving (ambientStart (N := N)) (Operators.ambientLaw N)
      (Paths.configurationLebesgue N) :=
  MeasurePreserving.symm (startEquiv N) (startAmbient_preserving N)

theorem ambient_row_memLp (g : Gas) (hg : ValidGas g) (t : Duration)
    (X : Paths.Start g.N) :
    MemLp (fun Z => containerSymKernel g 0 0 false t X (ambientStart Z)) 2
      (Operators.ambientLaw g.N) :=
  (kernel_row_memLp g hg t X).comp_measurePreserving (ambientStart_preserving g.N)

def kernelRow (g : Gas) (hg : ValidGas g) (t : Duration) (X : Paths.Start g.N) :
    Operators.ContainerL2 g.N :=
  (ambient_row_memLp g hg t X).toLp
    (fun Z => containerSymKernel g 0 0 false t X (ambientStart Z))

theorem kernelRow_ae (g : Gas) (hg : ValidGas g) (t : Duration) (X : Paths.Start g.N) :
    (fun Y => kernelRow g hg t X (startAmbient Y)) =ᵐ[Paths.configurationLebesgue g.N]
      fun Y => containerSymKernel g 0 0 false t X Y := by
  have h := (startAmbient_preserving g.N).quasiMeasurePreserving.ae_eq_comp
    (ambient_row_memLp g hg t X).coeFn_toLp
  simpa only [kernelRow, Function.comp_def, ambientStart_startAmbient] using h

theorem kernelRow_inner (g : Gas) (hg : ValidGas g) (t : Duration)
    (X : Paths.Start g.N) (f : Operators.ContainerL2 g.N) :
    inner ℂ (kernelRow g hg t X) f =
      ∫ Y in Paths.containerAllowed g.N g.L g.exclusion g.shape,
        containerSymKernel g 0 0 false t X Y * f (startAmbient Y)
          ∂Paths.configurationLebesgue g.N := by
  rw [L2.inner_def, ← (startAmbient_preserving g.N).integral_comp
    (startEquiv g.N).measurableEmbedding]
  rw [← integral_indicator (allowed_measurable g hg)]
  apply integral_congr_ae
  filter_upwards [kernelRow_ae g hg t X] with Y hY
  rw [hY]
  by_cases hD : Y ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape
  · rw [Set.indicator_of_mem hD, RCLike.inner_apply]
    simp only [containerSymKernel_zero g hg, Complex.star_def,
      Complex.conj_ofReal, mul_comm]
  · rw [Set.indicator_of_notMem hD, containerSymKernel_zero g hg,
      kernelMass_zero_outside g t X Y hD]
    simp

theorem heat_sum_finite (hs : N19ContainerSpectrumStatement) (g : Gas) (hg : ValidGas g)
    (t : Duration) : Operators.heatSum Operators.scalar (gasDomain g) Operators.kinetic t.val ≠ ⊤ := by
  simpa only [Operators.weightedHeatSum, Operators.weightedHeatWeight,
    Operators.heatSum, Operators.heatWeight, pow_zero, one_mul] using
    (hs g hg).2.2.2 0 t.val t.property

theorem kernelRow_norm_sq (g : Gas) (hg : ValidGas g) (t : Duration)
    (X : Paths.Start g.N) :
    ‖kernelRow g hg t X‖ ^ 2 =
      (containerSymKernel g 0 0 false (Paths.addDuration t t) X X).re := by
  have hhalf : Paths.halfDuration (Paths.addDuration t t) = t := by
    apply Subtype.ext
    change (t.val + t.val) / 2 = t.val
    ring
  rw [diagonal_factorization g hg, hhalf,
    ← SFLean.Full.W.OPW026.integral_sq_norm,
    ← (startAmbient_preserving g.N).integral_comp (startEquiv g.N).measurableEmbedding,
    ← integral_indicator (allowed_measurable g hg)]
  apply integral_congr_ae
  filter_upwards [kernelRow_ae g hg t X] with Y hY
  rw [hY]
  by_cases hD : Y ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape
  · simp only [Set.indicator_of_mem hD, containerSymKernel_zero g hg, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
  · simp [Set.indicator_of_notMem hD, containerSymKernel_zero g hg,
      kernelMass_zero_outside g t X Y hD]

theorem kernelRow_heat (hh : N19ContainerHeatKernelStatement)
    (g : Gas) (hg : ValidGas g) (t : Duration) (X : Paths.Start g.N) :
    kernelRow g hg t X = Operators.heatOperator (gasDomain g) Operators.kinetic
      Operators.kineticPair (Paths.halfDuration t).val
        (kernelRow g hg (Paths.halfDuration t) X) := by
  apply Lp.ext
  suffices he : (fun Y => kernelRow g hg t X (startAmbient Y)) =ᵐ[Paths.configurationLebesgue g.N]
      fun Y => Operators.heatOperator (gasDomain g) Operators.kinetic
        Operators.kineticPair (Paths.halfDuration t).val
          (kernelRow g hg (Paths.halfDuration t) X) (startAmbient Y) from by
    simpa only [Function.comp_def, startAmbient_ambientStart] using
      (ambientStart_preserving g.N).quasiMeasurePreserving.ae_eq_comp he
  have ha := hh g hg (Paths.halfDuration t) (kernelRow g hg (Paths.halfDuration t) X)
  filter_upwards [kernelRow_ae g hg t X, ha] with Y hY hheat
  rw [hY, hheat.2]
  have he : (∫ Z in Paths.containerAllowed g.N g.L g.exclusion g.shape,
      containerSymKernel g 0 0 false (Paths.halfDuration t) Y Z *
        kernelRow g hg (Paths.halfDuration t) X (startAmbient Z)
          ∂Paths.configurationLebesgue g.N) =
      ∫ Z in Paths.containerAllowed g.N g.L g.exclusion g.shape,
        containerSymKernel g 0 0 false (Paths.halfDuration t) Y Z *
          containerSymKernel g 0 0 false (Paths.halfDuration t) Z X
            ∂Paths.configurationLebesgue g.N := by
    apply integral_congr_ae
    filter_upwards [(kernelRow_ae g hg (Paths.halfDuration t) X).filter_mono
      (ae_mono Measure.restrict_le_self)] with Z hZ
    rw [hZ]
    congr 1
    simp only [containerSymKernel_zero g hg, kernelMass_symm g hg _ X Z]
  rw [he, complex_kernel_composition g hg, half_add]
  simp only [containerSymKernel_zero g hg, kernelMass_symm g hg _ X Y]

end SFLean.Full.W.MGX125
