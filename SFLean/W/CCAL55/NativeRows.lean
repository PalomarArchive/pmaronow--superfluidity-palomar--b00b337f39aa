module

public import SFLean.Full.Contrib.CCAL55.NativeHeat
public import SFLean.W.CCAL55.Transport
public import SFLean.W.CCAL55.Kernel
public import SFLean.W.CCAL.Model
public import SFLean.W.THW018.CarrierDensity
public import SFLean.W.CC01.CDT.Rows

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL55
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CCAL55
open SFLean.Full.Thermal.Energy

attribute [local irreducible] boseKernelMass

def nativeAmbient (j : ℕ) (X : Config j) : Operators.Ambient j :=
  SFLean.Full.W.F2OP008.assembleConfiguration (configurationEquiv j X)

theorem nativeAmbient_preserving (hlaw : ConfigurationLawStatement) (q : SUPC.Job) :
    MeasurePreserving (nativeAmbient q.N) (configLaw (energyParameters q).geometry q.N)
      (Operators.ambientLaw q.N) := by
  have hi := (SFLean.Full.W.F2OP008.configurationStart_measurePreserving q.N).symm
    (SFLean.Full.W.F2OP008.configurationHomeomorph q.N).toMeasurableEquiv
  exact hi.comp (configuration_preserving hlaw q)

theorem nativeAmbient_position (j : ℕ) (X : Config j) (i : Fin j) :
    Operators.position (nativeAmbient j X) i = pointEquiv (X i) := rfl

theorem point_distance (U : Set Point) (x y : Point) :
    dist (pointEquiv x) (pointEquiv y) = distance (.container U) x y := by
  rw [EuclideanSpace.dist_eq]
  simp only [pointEquiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply,
    Real.dist_eq, sq_abs, distance]

theorem nativeAmbient_allowed (q : SUPC.Job) (hq : SUPC.ShapeRange q) (X : Config q.N) :
    nativeAmbient q.N X ∈ Operators.containerAllowed q.N (SUPC.region q)
        (q.alpha / SUPC.density q) ↔
      X ∈ allowed (energyParameters q).geometry (radius (energyParameters q)) q.N univ := by
  rw [← SFLean.Full.W.CCAL.energy_density q hq]
  simp only [Operators.containerAllowed, nativeAmbient_position, allowed,
    energyParameters, physicalRegion, region, mem_preimage, mem_inter_iff,
    mem_univ, and_true, radius, mem_ofPred_eq]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    forall_congr' fun _ => by rw [point_distance]

theorem nativeKernel_eq_fixed (q : SUPC.Job) (t : Defs.Paths.Duration)
    (X Y : Config q.N) :
    nativeKernel q t X Y = Fix2.OP.containerKernel q.N (SUPC.region q)
      (q.alpha / SUPC.density q) t.val (nativeAmbient q.N X) (nativeAmbient q.N Y) := by
  unfold nativeKernel
  rw [boseKernelMass_eq_fixed]
  simp only [Fix2.OP.containerKernel, dite_eq_left t.property]
  rfl

theorem nativeKernel_memLp (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (hq : SUPC.ShapeRange q) (t : Defs.Paths.Duration) (X : Config q.N) :
    MemLp (nativeKernel q t X) 2 (configLaw (energyParameters q).geometry q.N) := by
  have hm := (SFLean.Full.W.CC01.CDT.row_memLp q.N (SUPC.region q)
    (q.alpha / SUPC.density q) (SUPC.region_open q hq) (SUPC.region_bounded q hq)
    t.val t.property (nativeAmbient q.N X)).comp_measurePreserving
      (nativeAmbient_preserving hlaw q)
  change MemLp (fun Y => nativeKernel q t X Y) 2 _
  simpa only [Function.comp_def, nativeKernel_eq_fixed] using hm

def nativeRow (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (hq : SUPC.ShapeRange q) (t : Defs.Paths.Duration) (X : Config q.N) :
    Scalar (energyParameters q).geometry q.N :=
  (nativeKernel_memLp hlaw q hq t X).toLp (nativeKernel q t X)

theorem nativeKernel_zero_right (q : SUPC.Job) (hq : SUPC.ShapeRange q)
    (t : Defs.Paths.Duration) (X Y : Config q.N)
    (hY : Y ∉ allowed (energyParameters q).geometry (radius (energyParameters q)) q.N univ) :
    nativeKernel q t X Y = 0 := by
  rw [nativeKernel_eq_fixed]
  exact SFLean.Full.W.CC01.CDT.kernel_zero_right q.N (SUPC.region q)
    (q.alpha / SUPC.density q) (SUPC.region_open q hq) t.val _ _
      (fun hy => hY ((nativeAmbient_allowed q hq Y).mp hy))

theorem nativeKernel_permute_right (q : SUPC.Job) (hq : SUPC.ShapeRange q)
    (t : Defs.Paths.Duration) (π : Equiv.Perm (Fin q.N)) (X Y : Config q.N) :
    nativeKernel q t X (fun i => Y (π i)) = nativeKernel q t X Y := by
  simp only [nativeKernel_eq_fixed]
  have he : nativeAmbient q.N (fun i => Y (π i)) =
      Operators.ambientPermute π (nativeAmbient q.N Y) := rfl
  rw [he]
  exact SFLean.Full.W.CC01.CDT.kernel_permute_right q.N (SUPC.region q)
    (q.alpha / SUPC.density q) (SUPC.region_open q hq) t.val π _ _

theorem nativeRow_mem_carrier (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (hq : SUPC.ShapeRange q) (t : Defs.Paths.Duration) (X : Config q.N) :
    nativeRow hlaw q hq t X ∈
      scalarCarrier (energyParameters q).geometry (radius (energyParameters q)) q.N true := by
  rw [SFLean.Full.W.THW018.CarrierDensityStatement_holds _
    (SFLean.Full.W.CCAL.energy_geometry_valid q hq)]
  constructor
  · filter_upwards [(nativeKernel_memLp hlaw q hq t X).coeFn_toLp] with Y hY
    intro hout
    exact hY.trans (nativeKernel_zero_right q hq t X Y hout)
  · intro _ π
    filter_upwards [(nativeKernel_memLp hlaw q hq t X).coeFn_toLp,
      (SFLean.Full.W.THW018.reindex_measurePreserving (energyParameters q).geometry q.N π).quasiMeasurePreserving.ae_eq_comp
          (nativeKernel_memLp hlaw q hq t X).coeFn_toLp] with Y hY hπ
    exact hπ.trans ((nativeKernel_permute_right q hq t π X Y).trans hY.symm)

theorem nativeKernel_mul_integrable (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (hq : SUPC.ShapeRange q) (t : Defs.Paths.Duration) (X : Config q.N)
    (f : Scalar (energyParameters q).geometry q.N) :
    Integrable (fun Y => nativeKernel q t X Y * f Y)
      (configLaw (energyParameters q).geometry q.N) :=
  (nativeKernel_memLp hlaw q hq t X).integrable_mul (Lp.memLp f)

theorem nativeRow_inner (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (hq : SUPC.ShapeRange q) (t : Defs.Paths.Duration) (X : Config q.N)
    (f : Scalar (energyParameters q).geometry q.N) :
    inner ℂ (nativeRow hlaw q hq t X) f =
      ∫ Y, nativeKernel q t X Y * f Y ∂configLaw (energyParameters q).geometry q.N := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(nativeKernel_memLp hlaw q hq t X).coeFn_toLp] with Y hY
  change (nativeRow hlaw q hq t X) Y = nativeKernel q t X Y at hY
  simp only [hY, RCLike.inner_apply, nativeKernel, Complex.conj_ofReal]
  ring

theorem boseKernelMass_ne_top (N : ℕ) (L : Defs.Paths.Length) (a : ℝ)
    (U : Set Defs.Paths.R3) (t : Defs.Paths.Duration) (X Y : Defs.Paths.Start N) :
    boseKernelMass N L a U t X Y ≠ ⊤ := by
  rw [boseKernelMass_eq_fixed]
  exact SFLean.Full.W.F2OP008.ContainerKernelFiniteStatementV2_holds _ _ _ _ _ _

theorem nativeKernel_square (q : SUPC.Job) (t : Defs.Paths.Duration) (X Y : Config q.N) :
    ENNReal.ofReal (‖nativeKernel q t X Y‖ ^ 2) =
      boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape t
        (configurationEquiv q.N X) (configurationEquiv q.N Y) ^ 2 := by
  unfold nativeKernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (boseKernelMass_ne_top _ _ _ _ _ _ _)]

theorem nativeRow_squareMass (hlaw : ConfigurationLawStatement) (q : SUPC.Job)
    (hq : SUPC.ShapeRange q) (t : Defs.Paths.Duration) (X : Config q.N) :
    (∫⁻ Y, boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape t
      (configurationEquiv q.N X) Y ^ 2 ∂Defs.Paths.configurationLebesgue q.N) =
        ENNReal.ofReal (‖nativeRow hlaw q hq t X‖ ^ 2) := by
  have hm : Measurable (fun Y : Defs.Paths.Start q.N =>
      boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape t
        (configurationEquiv q.N X) Y ^ 2) :=
    ((boseKernelMass_measurable q.N (SUPC.length q) (q.alpha / SUPC.density q)
      q.shape hq.1 t).comp (measurable_const.prodMk measurable_id)).pow_const 2
  erw [← (configuration_preserving hlaw q).lintegral_comp hm]
  calc
    _ = ∫⁻ Y, ENNReal.ofReal (‖nativeKernel q t X Y‖ ^ 2)
        ∂configLaw (energyParameters q).geometry q.N := by
      apply lintegral_congr
      intro Y
      exact (nativeKernel_square q t X Y).symm
    _ = _ := CC01.HalfTrace.integral_sq_norm _ (nativeKernel_memLp hlaw q hq t X)

end SFLean.Full.W.CCAL55
