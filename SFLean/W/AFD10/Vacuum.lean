module

public import SFLean.Full.Contrib.AFD.Dict
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD10
open SFLean.Full SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

theorem fieldKernel_vacuum (L : Defs.Paths.Length) (r u : ℝ)
    (W : Defs.Paths.R3 → ℝ) (X Y : Defs.Paths.Start 0) :
    Thermal.Slab.fieldKernel (.torus L) 0 r u W X Y = 1 := by
  have hs : Thermal.Slab.survival (.torus L) 0 r = univ := by
    ext x
    simp [Thermal.Slab.survival, Thermal.Slab.allowed]
  have ht (x : Thermal.Slab.Path 0) : Thermal.Slab.timePotential W x = 0 := by
    simp [Thermal.Slab.timePotential]
  simp only [Thermal.Slab.fieldKernel, hs, ht, mul_zero, Real.exp_zero,
    ENNReal.ofReal_one, Measure.restrict_univ, lintegral_one]
  rw [Thermal.Slab.freeBridge, Measure.sum_apply _ MeasurableSet.univ]
  rw [tsum_eq_single (default : Defs.Paths.Sector 0) (fun k hk =>
    (hk (Subsingleton.elim _ _)).elim)]
  simp [Defs.Paths.euclideanBridge, Defs.Paths.endpointWeight,
    Defs.Paths.normalizedEuclideanBridge,
    Measure.map_apply (Defs.Paths.measurable_euclideanPaths _ _ _ _) MeasurableSet.univ,
    Defs.Paths.independentNoise, Defs.Paths.Direction]

theorem slab_vacuum_law (q : SUPT.Job) (W : Defs.Paths.R3 → ℝ) :
    Thermal.Slab.fieldEquilibrium (SUPT.native q) 0 W =
      Thermal.Slab.positionLaw (SUPT.native q).geometry 0 := by
  have hm : Thermal.Slab.positionLaw (SUPT.native q).geometry 0 univ = 1 := by
    simp [Thermal.Slab.positionLaw, SUPT.native, Defs.Paths.startLaw,
      Defs.Paths.fundamentalCube, Defs.Paths.configurationLebesgue]
  have hf (r u : ℝ) (X Y : Defs.Paths.Start 0) :
      Thermal.Slab.fieldKernel (SUPT.native q).geometry 0 r u W X Y = 1 :=
    fieldKernel_vacuum _ _ _ _ _ _
  have hp : Thermal.Slab.fieldPartition (SUPT.native q) 0 W = 1 := by
    simp [Thermal.Slab.fieldPartition, hf, hm]
  simp [Thermal.Slab.fieldEquilibrium, hp, hf]

theorem gibbs_vacuum_law (p : Parameters) (d : ThermalData p.geometry)
    (W : Point → ℝ) (hn : ‖(d.eigenjet 0 W 0).1‖ = 1) :
    positionLaw (gibbs p d 0 W) = configLaw p.geometry 0 := by
  have hv (X : Config 0) : ENNReal.ofReal (‖(d.eigenjet 0 W 0).1 X‖ ^ 2) = 1 := by
    have hi := CC01.HalfTrace.integral_sq_norm
      (fun X => (d.eigenjet 0 W 0).1 X) (Lp.memLp (d.eigenjet 0 W 0).1)
    rw [Lp.toLp_coeFn, hn] at hi
    have he : (fun Y : Config 0 => ENNReal.ofReal (‖(d.eigenjet 0 W 0).1 Y‖ ^ 2)) =
        (fun _ => ENNReal.ofReal (‖(d.eigenjet 0 W 0).1 X‖ ^ 2)) := by
      funext Y
      rw [Subsingleton.elim Y X]
    rw [he, lintegral_const] at hi
    simpa [configLaw] using hi
  change (configLaw p.geometry 0).withDensity (fun X => ∑' k : ℕ,
    ENNReal.ofReal ((if k = 0 then (1 : ℝ) else 0) *
      ‖(d.eigenjet 0 W k).1 X‖ ^ 2)) = _
  have he (X : Config 0) : (∑' k : ℕ, ENNReal.ofReal
      ((if k = 0 then (1 : ℝ) else 0) * ‖(d.eigenjet 0 W k).1 X‖ ^ 2)) = 1 := by
    rw [tsum_eq_single 0]
    · simpa using hv X
    · intro k hk
      simp [hk]
  simp_rw [he]
  exact withDensity_one

end SFLean.Full.W.AFD10
