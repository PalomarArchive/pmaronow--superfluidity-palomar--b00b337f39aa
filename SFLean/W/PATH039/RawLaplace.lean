module

public import SFLean.W.PATH039.Sectors

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH039
open SFLean.Full.Defs.Paths SFLean.Full.Winding

def shiftedMass (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (v : R3) (π : Equiv.Perm (Fin N)) (k : Sector N) (X : Start N) : ℝ≥0∞ :=
  ((euclideanBridge N β X
    (fun i => liftedEndpoint N L (fun i => X (π i)) k i - v)).map
      (projectedPath N L)) (survives N L a)

theorem shifted_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N)
    (k : Sector N) (v : R3) :
    liftedEndpoint N L (fun i => Y i - v) k =
      fun i => liftedEndpoint N L Y k i - v := by
  funext i
  simp only [liftedEndpoint]
  abel

theorem measurable_shiftedMass (hjoint : EuclideanKernelMeasurableStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (v : R3) (π : Equiv.Perm (Fin N)) (k : Sector N) :
    Measurable (shiftedMass N L a β v π k) := by
  have hX : Measurable (fun X : Start N =>
      (X, fun i => liftedEndpoint N L (fun i => X (π i)) k i - v)) := by
    exact (show Continuous (fun X : Start N =>
      (X, fun i => liftedEndpoint N L (fun i => X (π i)) k i - v)) by
        unfold liftedEndpoint; fun_prop).measurable
  exact Measurable.comp
    (g := fun p : Start N × Start N =>
      ((euclideanBridge N β p.1 p.2).map (projectedPath N L)) (survives N L a))
    (f := fun X : Start N =>
      (X, fun i => liftedEndpoint N L (fun i => X (π i)) k i - v))
    (measurable_bridge_survival hjoint hdom N L a β) hX

theorem kernel_shiftedMass (hrep : BridgeRepresentativeStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (v : R3) (X : Start N) :
    symmetrizedKernel N L a β (projectConfiguration N L X)
      (translate N L (-v) (projectConfiguration N L X)) =
      (N.factorial : ℝ≥0∞)⁻¹ *
        ∑' π : Equiv.Perm (Fin N), ∑' k : Sector N, shiftedMass N L a β v π k X := by
  unfold symmetrizedKernel
  rw [tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [← project_permuted_shift N L X π v,
    killedKernel_from_representatives hrep N L a β,
    torusBridge, Measure.sum_apply _ (hdom.1 N L a).2.measurableSet]
  apply tsum_congr
  intro k
  rw [shifted_liftedEndpoint]
  rfl

theorem overlap_shiftedMass (hjoint : EuclideanKernelMeasurableStatement)
    (hend : EuclideanEndpointStatement) (hrep : BridgeRepresentativeStatement)
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (v : R3) :
    overlap N L a β v = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑' π : Equiv.Perm (Fin N), ∑' k : Sector N,
        ∫⁻ X, shiftedMass N L a β v π k X ∂startLaw N L := by
  rw [overlap_lift_integral hjoint hend hdom N L a β v]
  simp only [kernel_shiftedMass hrep hdom N L a β v]
  rw [lintegral_const_mul]
  · congr 1
    rw [lintegral_tsum]
    · apply tsum_congr
      intro π
      exact lintegral_tsum fun k =>
        (measurable_shiftedMass hjoint hdom N L a β v π k).aemeasurable
    · intro π
      exact (Measurable.tsum fun k =>
        measurable_shiftedMass hjoint hdom N L a β v π k).aemeasurable
  · exact Measurable.tsum fun π => Measurable.tsum fun k =>
      measurable_shiftedMass hjoint hdom N L a β v π k

theorem RawLaplaceStatement_holds : SFLean.Full.Winding.RawLaplaceStatement := by
  intro hex huniq hend hwind hnorm hsquare hweight hsurv hsector hjoint hrep hdom
    _hdisp _hwindmeas N L a β t
  rw [raw_laplace_sectors hex huniq hend hwind hjoint hdom N L a β t,
    overlap_shiftedMass hjoint hend hrep hdom N L a β (shearVector L β t)]
  have hshear := hsector hex huniq hend hwind hnorm hsquare hweight hsurv hdom
  simp only [hshear N L a β, shiftedMass]
  simp_rw [lintegral_const_mul' _ _ (show gaussianBound N L β t ≠ ⊤ from ENNReal.ofReal_ne_top)]
  simp only [ENNReal.tsum_mul_left]
  ac_rfl

end SFLean.Full.W.PATH039
