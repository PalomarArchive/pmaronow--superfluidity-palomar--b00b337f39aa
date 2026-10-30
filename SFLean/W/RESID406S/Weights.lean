module

public import SFLean.W.RESID310.BridgeKernel
public import SFLean.W.RESID405.Bridge
public import SFLean.W.RESID406.Potential
public import SFLean.W.AFD09.FieldWeight

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID406S
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib
open SFLean.Full.Contrib.SUPT

theorem timeLaw_eq : Fix2.OP.timeLaw = Magnetic.timeLaw := by
  unfold Fix2.OP.timeLaw Magnetic.timeLaw
  congr 1
  funext u
  exact WSFK.clampTime_eq u

theorem timePotential_eq {N : ℕ} (W : R3 → ℝ) (hW : Measurable W)
    (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (x : ContainerPath N) :
    Thermal.Slab.timePotential W x = ∫ u, ∑ i, W (x u i) ∂Fix2.OP.timeLaw := by
  rw [timeLaw_eq]
  exact AFD09.timePotential_eq W hW hb x

def survivingPaths (a : CMM.Application) (σ : Assignment a.q.N (a.nstar + 1)) :
    Set (ContainerPath a.q.N) :=
  {x | ∀ u : Time, (fun i => Thermal.Slab.canonical a.q.geometry (x u i)) ∈
    colorAllowed a.geometry σ}

def pathWeight (a : CMM.Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration)
    (x : ContainerPath a.q.N) : ℝ :=
  (survivingPaths a σ).indicator
    (fun x => Real.exp (-t.val * sectorGap a.geometry σ +
      t.val * Thermal.Slab.timePotential W x)) x

theorem survivingPaths_measurable (a : CMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) : MeasurableSet (survivingPaths a σ) :=
  (F2SAN005.measurable_colorSurvival a ha σ).preimage
    (F2SAN005.continuous_splitPaths a.q.N).measurable

theorem pathWeight_measurable (a : CMM.Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) :
    Measurable (pathWeight a W σ t) :=
  ((measurable_const.add ((AFD09.measurable_timePotential W hW.1 hW.2.1).const_mul
    t.val)).exp).indicator (survivingPaths_measurable a ha σ)

theorem pathWeight_nonneg (a : CMM.Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (x : ContainerPath a.q.N) :
    0 ≤ pathWeight a W σ t x :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x

theorem pathWeight_bound (a : CMM.Application) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (x : ContainerPath a.q.N) :
    ‖pathWeight a W σ t x‖ ≤ Real.exp (t.val * (|sectorGap a.geometry σ| + a.q.N)) := by
  rw [Real.norm_of_nonneg (pathWeight_nonneg a W σ t x)]
  unfold pathWeight
  by_cases hx : x ∈ survivingPaths a σ
  · rw [indicator_of_mem hx]
    apply Real.exp_le_exp.mpr
    have hb := (AMM.TimePotentialBoundStatement_holds a.q.geometry W hW a.q.N x).2
    have hg := neg_le_abs (sectorGap a.geometry σ)
    nlinarith [t.property]
  · rw [indicator_of_notMem hx]
    exact (Real.exp_pos _).le

theorem noiseWeight_integrable (a : CMM.Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    Integrable (fun w => pathWeight a W σ t
      (mixedPaths a.q.N t (colorCoefficients σ) X Y w)) (independentNoise a.q.N) := by
  let : IsProbabilityMeasure (independentNoise a.q.N) := WSFK.noise_probability a.q.N
  exact Integrable.of_bound
    ((pathWeight_measurable a ha W hW σ t).comp
      (WSFK.measurable_mixedPaths a.q.N t _ X Y)).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun w => pathWeight_bound a W hW σ t _)

theorem product_euclidean_bridge (a : CMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    Measure.pi (fun i : Fin a.q.N => euclideanBridge 1
      (Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val))
      (fun _ => X i) (fun _ => Y i)) =
      (mixedEuclideanBridge a.q.N t (colorCoefficients σ) (colorCoefficients_pos σ) X Y).map
        (F2SAN005.splitPaths a.q.N) := by
  rw [RESID310.split_mixed_bridge]
  apply congrArg Measure.pi
  funext i
  congr 1
  apply Subtype.ext
  have hp : 0 < kineticCoefficient 3 σ i * t.val :=
    mul_pos (colorCoefficients_pos σ i) t.property
  change (if 0 < kineticCoefficient 3 σ i * t.val then
    kineticCoefficient 3 σ i * t.val else 1) = t.val * colorCoefficients σ i
  simp only [hp, ite_true]
  exact mul_comm _ _

end SFLean.Full.W.RESID406S
