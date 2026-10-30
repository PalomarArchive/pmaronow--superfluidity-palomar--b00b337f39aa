module

public import SFLean.W.PATH039.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH039
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem measurable_sector_kernel (hjoint : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (fun X : Start N =>
      (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (fun x => (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L)) := by
  have he : Measurable (fun x : ContainerPath N =>
      (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L) :=
    measurable_const.prodMk (continuous_projectedPath N L).measurable
  have hX : Measurable (fun X : Start N =>
      (X, liftedEndpoint N L (fun i => X (π i)) k)) := by
    apply measurable_id.prodMk
    apply (measurable_liftedEndpoint N L k).comp
    exact (show Continuous (fun X : Start N => fun i => X (π i)) by fun_prop).measurable
  exact Measurable.comp
    (g := fun μ : Measure (ContainerPath N) => μ.map
      (fun x => (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L))
    (f := fun X : Start N =>
      euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k))
    (Measure.measurable_map _ he)
    (Measurable.comp (g := fun p : Start N × Start N => euclideanBridge N β p.1 p.2)
      (f := fun X : Start N => (X, liftedEndpoint N L (fun i => X (π i)) k))
      (hjoint N β) hX)

theorem sector_survival_mass (hjoint : EuclideanKernelMeasurableStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (π : Equiv.Perm (Fin N)) (k : Sector N) :
    sectorLaw N L β π k {s | s.2 ∈ survives N L a} =
      ∫⁻ X, ((euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (projectedPath N L)) (survives N L a) ∂startLaw N L := by
  have hs := (hdom.1 N L a).2.measurableSet
  have hs' : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} :=
    hs.preimage measurable_snd
  have he : Measurable (fun x : ContainerPath N =>
      (⟨π, π.bijective⟩, projectedPath N L x) : ContainerPath N → Sample N L) :=
    measurable_const.prodMk (continuous_projectedPath N L).measurable
  unfold sectorLaw
  rw [Measure.bind_apply hs' (measurable_sector_kernel hjoint N L β π k).aemeasurable]
  apply lintegral_congr
  intro X
  rw [Measure.map_apply he hs',
    Measure.map_apply (continuous_projectedPath N L).measurable hs]
  rfl

theorem sector_laplace_integral
    (hex : LiftExistsStatement) (huniq : LiftDisplacementUniqueStatement)
    (hend : EuclideanEndpointStatement) (hwind : WindingSectorStatement)
    (hjoint : EuclideanKernelMeasurableStatement) (hdom : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (π : Equiv.Perm (Fin N))
    (k : Sector N) (t : R3) :
    (∫⁻ s in {s : Sample N L | s.2 ∈ survives N L a},
      ENNReal.ofReal (Real.exp (inner ℝ t (winding N L s))) ∂sectorLaw N L β π k) =
    ∫⁻ X, (∫⁻ _x in survives N L a,
      ENNReal.ofReal (Real.exp (inner ℝ t (∑ i, integerVector (k i))))
      ∂(euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
        (projectedPath N L)) ∂startLaw N L := by
  calc
    _ = ∫⁻ _s in {s : Sample N L | s.2 ∈ survives N L a},
        ENNReal.ofReal (Real.exp (inner ℝ t (∑ i, integerVector (k i))))
        ∂sectorLaw N L β π k := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (hwind hex huniq hend N L β π k)] with s hs
      rw [hs]
    _ = ENNReal.ofReal (Real.exp (inner ℝ t (∑ i, integerVector (k i)))) *
        sectorLaw N L β π k {s | s.2 ∈ survives N L a} := setLIntegral_const _ _
    _ = _ := by
      simp only [setLIntegral_const]
      rw [sector_survival_mass hjoint hdom N L a β π k,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem raw_laplace_sectors
    (hex : LiftExistsStatement) (huniq : LiftDisplacementUniqueStatement)
    (hend : EuclideanEndpointStatement) (hwind : WindingSectorStatement)
    (hjoint : EuclideanKernelMeasurableStatement) (hdom : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (t : R3) :
    laplace (rawBose N L a β) (winding N L) t =
      (N.factorial : ℝ≥0∞)⁻¹ * ∑' π : Equiv.Perm (Fin N), ∑' k : Sector N,
        ∫⁻ X, (∫⁻ _x in survives N L a,
          ENNReal.ofReal (Real.exp (inner ℝ t (∑ i, integerVector (k i))))
          ∂(euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
            (projectedPath N L)) ∂startLaw N L := by
  have hs : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} :=
    (hdom.1 N L a).2.measurableSet.preimage measurable_snd
  unfold laplace rawBose
  rw [lintegral_smul_measure]
  simp only [Measure.restrict_sum _ hs, lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro π
  apply tsum_congr
  intro k
  exact sector_laplace_integral hex huniq hend hwind hjoint hdom N L a β π k t

end SFLean.Full.W.PATH039
