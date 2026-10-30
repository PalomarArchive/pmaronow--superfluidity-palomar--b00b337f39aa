module

public import SFLean.W.HFKA06.KernelMeasurability
public import OAI.Analysis.HardSphere.Bridges.BridgeAssemble
public import SFLean.Full.Contrib.UFK09.PeriodicKernelHermitian
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK09
open SFLean.Full.Contrib.BHYP
open SFLean.Full.W.HFKA

def bridgeCoordinates (ι : Type) [MeasurableSpace (Defs.Paths.Noise)]
    (ω : ι → Defs.Paths.Noise) : ι → C(Defs.Paths.Time, ℝ) :=
  fun i => Defs.Paths.bridge (ω i)

theorem bridgeCoordinates_measurable (ι : Type) :
    Measurable (bridgeCoordinates ι) :=
  Measurable.of_eval fun i =>
    Defs.Paths.measurable_bridge.comp (measurable_pi_apply i)

def periodicCurve (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : Euclidean ι)
    (b : ι → C(Defs.Paths.Time, ℝ)) : C(Defs.Paths.Time, Periodic ι L) :=
  ⟨fun s => periodicProject ι L (fun i =>
    x i + s.val * (y i - x i) + Real.sqrt (2 * κ i * t.val) * b i s), by
      unfold periodicProject
      fun_prop⟩

def reverseBridgeCoordinates {ι : Type} (b : ι → C(Defs.Paths.Time, ℝ)) :
    ι → C(Defs.Paths.Time, ℝ) :=
  fun i => OAI.HardSphere.Wiener.bridgeReverse (b i)

theorem reverseBridgeCoordinates_measurable (ι : Type) :
    Measurable (reverseBridgeCoordinates (ι := ι)) :=
  Measurable.of_eval fun i =>
    OAI.HardSphere.Wiener.bridgeReverse.continuous.measurable.comp
      (measurable_pi_apply i)

def periodicLiftEndpoint (ι : Type) [Fintype ι] (L : Operators.Length)
    (x : Periodic ι L) (k : ι → ℤ) : Euclidean ι :=
  WithLp.toLp 2 (fun i => periodicRepresentative ι L x i + L.val * (k i : ℝ))

theorem pathWeight_zero_reversal {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (G : Set X) (t : Defs.Paths.Duration)
    (p q : C(Defs.Paths.Time, X))
    (hpq : ∀ s, p s = q (OAI.HardSphere.Wiener.reverseTime s)) :
    pathWeight G (fun _ => 0) t p = pathWeight G (fun _ => 0) t q := by
  have hs : (∀ s, p s ∈ G) ↔ ∀ s, q s ∈ G := by
    constructor
    · intro h s
      have hx := h (OAI.HardSphere.Wiener.reverseTime s)
      simpa only [hpq, OAI.HardSphere.Wiener.reverseTime_reverse] using hx
    · intro h s
      rw [hpq s]
      exact h (OAI.HardSphere.Wiener.reverseTime s)
  by_cases h : ∀ s, p s ∈ G
  · have hq := hs.mp h
    simp [pathWeight, h, hq]
  · have hq : ¬ ∀ s, q s ∈ G := fun hq => h (hs.mpr hq)
    unfold pathWeight
    rw [if_neg h, if_neg hq]

theorem periodicCurve_reverse_lift (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) (k : ι → ℤ)
    (b : ι → C(Defs.Paths.Time, ℝ)) (s : Defs.Paths.Time) :
    periodicCurve ι L κ t (WithLp.toLp 2 (periodicRepresentative ι L x))
        (periodicLiftEndpoint ι L y k) (reverseBridgeCoordinates b) s =
      periodicCurve ι L κ t (WithLp.toLp 2 (periodicRepresentative ι L y))
        (periodicLiftEndpoint ι L x (fun i => -k i)) b
        (OAI.HardSphere.Wiener.reverseTime s) := by
  ext i
  change ((periodicRepresentative ι L x i + s.val *
      ((periodicRepresentative ι L y i + L.val * (k i : ℝ)) -
        periodicRepresentative ι L x i) +
      Real.sqrt (2 * κ i * t.val) *
        OAI.HardSphere.Wiener.bridgeReverse (b i) s : ℝ) : AddCircle L.val) =
    ((periodicRepresentative ι L y i + (OAI.HardSphere.Wiener.reverseTime s).val *
      ((periodicRepresentative ι L x i + L.val * ((-k i : ℤ) : ℝ)) -
        periodicRepresentative ι L y i) +
      Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s) : ℝ) :
        AddCircle L.val)
  have hs : (OAI.HardSphere.Wiener.reverseTime s).val = 1 - s.val := rfl
  have hreal : periodicRepresentative ι L x i + s.val *
      ((periodicRepresentative ι L y i + L.val * (k i : ℝ)) -
        periodicRepresentative ι L x i) +
      Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s) =
    (periodicRepresentative ι L y i + (OAI.HardSphere.Wiener.reverseTime s).val *
      ((periodicRepresentative ι L x i + L.val * ((-k i : ℤ) : ℝ)) -
        periodicRepresentative ι L y i) +
      Real.sqrt (2 * κ i * t.val) * b i (OAI.HardSphere.Wiener.reverseTime s)) +
        L.val * (k i : ℝ) := by
    rw [hs]
    push_cast
    ring
  simp only [OAI.HardSphere.Wiener.bridgeReverse,
    ContinuousMap.compCLM_apply, ContinuousMap.comp_apply]
  rw [hreal, AddCircle.coe_add]
  have hperiod : ((L.val * (k i : ℝ) : ℝ) : AddCircle L.val) = 0 := by
    apply (AddCircle.coe_eq_zero_iff _).2
    exact ⟨k i, by simp [smul_eq_mul, mul_comm]⟩
  simp [hperiod]

theorem bridgeCoordinates_map (ι : Type) [Fintype ι] [DecidableEq ι] :
    (bridgeNoiseLaw ι).map (bridgeCoordinates ι) =
      Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw) := by
  unfold bridgeNoiseLaw bridgeCoordinates Defs.Paths.bridgeLaw Defs.Paths.noiseLaw
  rw [Measure.pi_map_pi (fun _ => Defs.Paths.measurable_bridge.aemeasurable)]

theorem reverseBridgeCoordinates_preserving (ι : Type) [Fintype ι] :
    MeasurePreserving (reverseBridgeCoordinates (ι := ι))
      (Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw))
      (Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw)) := by
  letI : IsProbabilityMeasure Defs.Paths.bridgeLaw := by
    unfold Defs.Paths.bridgeLaw Defs.Paths.noiseLaw
    infer_instance
  have hs : MeasurePreserving OAI.HardSphere.Wiener.bridgeReverse
      Defs.Paths.bridgeLaw Defs.Paths.bridgeLaw := by
    rw [SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2]
    exact OAI.HardSphere.Wiener.bridgeReverse_preserving
  exact measurePreserving_pi (fun _ : ι => Defs.Paths.bridgeLaw)
    (fun _ : ι => Defs.Paths.bridgeLaw) (fun _ => hs)

theorem periodicCurve_measurable (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Euclidean ι) :
    Measurable (fun b : ι → C(Defs.Paths.Time, ℝ) => periodicCurve ι L κ t x y b) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ι → C(Defs.Paths.Time, ℝ)) × Defs.Paths.Time =>
    fun i => ((x i + z.2.val * (y i - x i) +
      Real.sqrt (2 * κ i * t.val) * z.1 i z.2 : ℝ) : AddCircle L.val))
  fun_prop

theorem periodicCurve_weight_integrable (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (x y : Euclidean ι) :
    Integrable (fun b : ι → C(Defs.Paths.Time, ℝ) =>
      pathWeight G (fun _ => 0) t (periodicCurve ι L κ t x y b))
      (Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw)) := by
  letI : IsProbabilityMeasure Defs.Paths.bridgeLaw := by
    unfold Defs.Paths.bridgeLaw Defs.Paths.noiseLaw
    infer_instance
  letI : IsProbabilityMeasure (Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw)) :=
    inferInstance
  exact SFLean.Full.W.HFKA.bridgeWeight_integrable
    (Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw)) G hG (fun _ => 0)
    measurable_const 0 (by intro _; simp) t
    (fun b => periodicCurve ι L κ t x y b)
    (periodicCurve_measurable ι L κ t x y)

theorem periodicCurve_weight_integral_eq (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (x y : Euclidean ι) :
    (∫ noise, pathWeight G (fun _ => 0) t
      (periodicBridgePath ι L κ t x y noise) ∂bridgeNoiseLaw ι) =
    ∫ b, pathWeight G (fun _ => 0) t (periodicCurve ι L κ t x y b)
      ∂(Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw)) := by
  let μ := Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw)
  let F := fun b : ι → C(Defs.Paths.Time, ℝ) =>
    pathWeight G (fun _ => 0) t (periodicCurve ι L κ t x y b)
  have hF : AEStronglyMeasurable F μ := by
    exact ((SFLean.Full.W.HFKA.measurable_pathWeight G hG (fun _ => 0)
      measurable_const 0 (by intro _; simp) t).comp
        (periodicCurve_measurable ι L κ t x y)).aestronglyMeasurable
  have hFmap : AEStronglyMeasurable F
      ((bridgeNoiseLaw ι).map (bridgeCoordinates ι)) := by
    rw [bridgeCoordinates_map]
    exact hF
  change ∫ noise, F (bridgeCoordinates ι noise) ∂bridgeNoiseLaw ι = ∫ b, F b ∂μ
  calc
    _ = ∫ b, F b ∂((bridgeNoiseLaw ι).map (bridgeCoordinates ι)) :=
      (integral_map (bridgeCoordinates_measurable ι).aemeasurable hFmap).symm
    _ = ∫ b, F b ∂μ := by rw [bridgeCoordinates_map]

theorem periodicBridgeExpectation_reverse (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (x y : Periodic ι L)
    (k : ι → ℤ) :
    (∫ noise, pathWeight G (fun _ => 0) t
      (periodicBridgePath ι L κ t
        (WithLp.toLp 2 (periodicRepresentative ι L x)) (periodicLiftEndpoint ι L y k) noise)
      ∂bridgeNoiseLaw ι) =
    ∫ noise, pathWeight G (fun _ => 0) t
      (periodicBridgePath ι L κ t
        (WithLp.toLp 2 (periodicRepresentative ι L y))
        (periodicLiftEndpoint ι L x (fun i => -k i)) noise) ∂bridgeNoiseLaw ι := by
  let μ := Measure.pi (fun _ : ι => Defs.Paths.bridgeLaw)
  let F := fun b : ι → C(Defs.Paths.Time, ℝ) =>
    pathWeight G (fun _ => 0) t
      (periodicCurve ι L κ t
        (WithLp.toLp 2 (periodicRepresentative ι L x)) (periodicLiftEndpoint ι L y k) b)
  let H := fun b : ι → C(Defs.Paths.Time, ℝ) =>
    pathWeight G (fun _ => 0) t
      (periodicCurve ι L κ t
        (WithLp.toLp 2 (periodicRepresentative ι L y))
        (periodicLiftEndpoint ι L x (fun i => -k i)) b)
  have hF := periodicCurve_weight_integrable ι L κ t G hG
    (WithLp.toLp 2 (periodicRepresentative ι L x)) (periodicLiftEndpoint ι L y k)
  have hH := periodicCurve_weight_integrable ι L κ t G hG
    (WithLp.toLp 2 (periodicRepresentative ι L y))
    (periodicLiftEndpoint ι L x (fun i => -k i))
  have hcomp : ∫ b, F (reverseBridgeCoordinates b) ∂μ = ∫ b, F b ∂μ := by
    letI : IsProbabilityMeasure Defs.Paths.bridgeLaw := by
      unfold Defs.Paths.bridgeLaw Defs.Paths.noiseLaw
      infer_instance
    have hp := reverseBridgeCoordinates_preserving ι
    have hFmap : AEStronglyMeasurable F (μ.map reverseBridgeCoordinates) := by
      rw [hp.map_eq]
      exact hF.aestronglyMeasurable
    calc
      _ = ∫ b, F b ∂(μ.map reverseBridgeCoordinates) :=
        (integral_map (reverseBridgeCoordinates_measurable ι).aemeasurable
          hFmap).symm
      _ = ∫ b, F b ∂μ := by rw [hp.map_eq]
  have hpoint : ∀ b, F (reverseBridgeCoordinates b) = H b := by
    intro b
    apply pathWeight_zero_reversal
    intro s
    exact periodicCurve_reverse_lift ι L κ t x y k b s
  calc
    _ = ∫ b, F b ∂μ := periodicCurve_weight_integral_eq ι L κ t G hG _ _
    _ = ∫ b, F (reverseBridgeCoordinates b) ∂μ := hcomp.symm
    _ = ∫ b, H b ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = _ := (periodicCurve_weight_integral_eq ι L κ t G hG _ _).symm

theorem periodicGaussianDensity_reverse_lift (ι : Type) [Fintype ι]
    (L : Operators.Length) (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) (k : ι → ℤ) :
    gaussianDensity ι κ t
        (WithLp.toLp 2 (periodicRepresentative ι L x))
        (periodicLiftEndpoint ι L y k) =
      gaussianDensity ι κ t
        (WithLp.toLp 2 (periodicRepresentative ι L y))
        (periodicLiftEndpoint ι L x (fun i => -k i)) := by
  unfold gaussianDensity
  apply Finset.prod_congr rfl
  intro i hi
  have hcoord :
      (periodicLiftEndpoint ι L y k i -
        WithLp.toLp 2 (periodicRepresentative ι L x) i) ^ 2 =
      (periodicLiftEndpoint ι L x (fun i => -k i) i -
        WithLp.toLp 2 (periodicRepresentative ι L y) i) ^ 2 := by
    simp only [periodicLiftEndpoint, PiLp.toLp_apply, Int.cast_neg]
    ring
  rw [hcoord]

def periodicZeroMassSummand (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L))
    (t : Defs.Paths.Duration) (x y : Periodic ι L) (k : ι → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianDensity ι κ t
    (WithLp.toLp 2 (periodicRepresentative ι L x)) (periodicLiftEndpoint ι L y k) *
    ∫ noise, pathWeight G (fun _ => 0) t
      (periodicBridgePath ι L κ t
        (WithLp.toLp 2 (periodicRepresentative ι L x))
        (periodicLiftEndpoint ι L y k) noise) ∂bridgeNoiseLaw ι)

theorem periodicMass_zero_symmetric (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G (fun _ => 0) t x y =
      periodicMass ι L κ G (fun _ => 0) t y x := by
  classical
  change (∑' k, periodicZeroMassSummand ι L κ G t x y k) =
    ∑' k, periodicZeroMassSummand ι L κ G t y x k
  calc
    _ = ∑' k, periodicZeroMassSummand ι L κ G t y x (-k) := by
      apply tsum_congr
      intro k
      unfold periodicZeroMassSummand
      apply congrArg ENNReal.ofReal
      rw [periodicGaussianDensity_reverse_lift ι L κ t x y k,
        periodicBridgeExpectation_reverse ι L κ t G hG x y k]
      have hk : (fun i => -k i) = -k := by funext i; rfl
      rw [hk]
    _ = ∑' k, periodicZeroMassSummand ι L κ G t y x k :=
      (Equiv.neg (ι → ℤ)).tsum_eq _

theorem periodicZeroKernel_hermitian (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) (κ : ι → ℝ) (_hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    periodicKernel ι L κ G (fun _ => 0) t x y =
      star (periodicKernel ι L κ G (fun _ => 0) t y x) := by
  unfold periodicKernel
  rw [periodicMass_zero_symmetric ι L κ G hG t x y]
  split_ifs <;> simp

end SFLean.Full.W.UFK09
