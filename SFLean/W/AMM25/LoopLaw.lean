module

public import SFLean.W.AMM25.Constant

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM25

theorem freeBridge_initial (g : Geometry) (J : ℕ) (s : ℝ) (X Y : Start J) :
    ∀ᵐ x ∂freeBridge g J s X Y, x zeroTime = X := by
  cases g with
  | container U =>
    exact (Measure.ae_smul_measure
      (OAIBridge.euclidean_endpoint J (duration s) X Y).2 _).mono fun x hx => hx.1
  | torus L =>
    apply Measure.ae_sum_iff.mpr
    intro k
    exact (Measure.ae_smul_measure
      (OAIBridge.euclidean_endpoint J (duration s) X (liftedEndpoint J L Y k)).2 _).mono
        fun x hx => hx.1

theorem loop_initial_weighted (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) (F : Start J → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (x zeroTime) * ENNReal.ofReal (Real.exp (beta q * timePotential W x))
      ∂loopMeasure q J) =
    ∫⁻ X, F X * diagonalWeight q J W X ∂positionLaw q.geometry J := by
  have hw : Measurable (fun x : Path J =>
      ENNReal.ofReal (Real.exp (beta q * timePotential W x))) :=
    ((measurable_timePotential hW).const_mul (beta q)).exp.ennreal_ofReal
  have he : Measurable (fun x : Path J => x zeroTime) := ContinuousMap.measurable_eval _
  have hi (X : Start J) (π : Equiv.Perm (Fin J)) :
      (∫⁻ x in survival q.geometry J (radius q),
        F (x zeroTime) * ENNReal.ofReal (Real.exp (beta q * timePotential W x))
          ∂freeBridge q.geometry J (beta q) X (fun i => X (π i))) =
      F X * fieldKernel q.geometry J (radius q) (beta q) W X (fun i => X (π i)) := by
    calc
      _ = ∫⁻ x in survival q.geometry J (radius q),
          F X * ENNReal.ofReal (Real.exp (beta q * timePotential W x))
            ∂freeBridge q.geometry J (beta q) X (fun i => X (π i)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (freeBridge_initial q.geometry J (beta q) X
          (fun i => X (π i)))] with x hx
        rw [hx]
      _ = _ := lintegral_const_mul (F X) hw
  rw [lintegral_loop q J hg
    (fun x : Path J => F (x zeroTime) * ENNReal.ofReal (Real.exp (beta q * timePotential W x)))
    ((hF.comp he).mul hw)]
  simp_rw [hi, ← Finset.mul_sum]
  rw [← lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]
  apply lintegral_congr
  intro X
  dsimp only [diagonalWeight]
  ac_rfl

def weightedLoopMeasure (q : Parameters) (J : ℕ) (W : R3 → ℝ) : Measure (Path J) :=
  (loopMeasure q J).withDensity
    (fun x => ENNReal.ofReal (Real.exp (beta q * timePotential W x)))

def normalizedLoopMeasure (q : Parameters) (J : ℕ) (W : R3 → ℝ) : Measure (Path J) :=
  (fieldPartition q J W)⁻¹ • weightedLoopMeasure q J W

theorem weighted_loop_mass (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) :
    weightedLoopMeasure q J W univ = fieldPartition q J W := by
  rw [weightedLoopMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simpa only [one_mul, mul_one] using loop_laplace q J hg hW 1

theorem weighted_loop_initial (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) :
    (weightedLoopMeasure q J W).map (fun x => x zeroTime) =
      (positionLaw q.geometry J).withDensity (diagonalWeight q J W) := by
  have hw : Measurable (fun x : Path J =>
      ENNReal.ofReal (Real.exp (beta q * timePotential W x))) :=
    ((measurable_timePotential hW).const_mul (beta q)).exp.ennreal_ofReal
  have hd : Measurable (diagonalWeight q J W) := by
    simpa only [one_mul] using measurable_diagonalWeight q J hg hW 1
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (ContinuousMap.measurable_eval zeroTime), weightedLoopMeasure,
    lintegral_withDensity_eq_lintegral_mul (loopMeasure q J)
      (g := fun x : Path J => F (x zeroTime)) hw
      (hF.comp (ContinuousMap.measurable_eval zeroTime)),
    lintegral_withDensity_eq_lintegral_mul _ hd hF]
  simpa only [Pi.mul_apply, mul_comm] using loop_initial_weighted q J hg hW F hF

theorem normalized_loop_initial (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) :
    (normalizedLoopMeasure q J W).map (fun x => x zeroTime) = fieldEquilibrium q J W := by
  have hd : Measurable (diagonalWeight q J W) := by
    simpa only [one_mul] using measurable_diagonalWeight q J hg hW 1
  rw [normalizedLoopMeasure,
    Measure.map_smul _ (ContinuousMap.measurable_eval zeroTime).aemeasurable,
    weighted_loop_initial q J hg hW, fieldEquilibrium_diagonal,
    ← withDensity_smul _ hd]
  rfl

theorem normalized_loop_probability (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W : R3 → ℝ} (hW : boundedField q.geometry W) :
    IsProbabilityMeasure (normalizedLoopMeasure q J W) := by
  obtain ⟨hp, hf⟩ := hZ J hJ W hW
  constructor
  rw [normalizedLoopMeasure, Measure.smul_apply, weighted_loop_mass q J hg hW,
    smul_eq_mul, ENNReal.inv_mul_cancel hp.ne' hf.ne]

theorem normalized_loop_density (q : Parameters) (J : ℕ) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) :
    normalizedLoopMeasure q J W = (loopMeasure q J).withDensity
      (fun x => (fieldPartition q J W)⁻¹ *
        ENNReal.ofReal (Real.exp (beta q * timePotential W x))) := by
  have hw : Measurable (fun x : Path J =>
      ENNReal.ofReal (Real.exp (beta q * timePotential W x))) :=
    ((measurable_timePotential hW).const_mul (beta q)).exp.ennreal_ofReal
  rw [normalizedLoopMeasure, weightedLoopMeasure, ← withDensity_smul _ hw]
  rfl

theorem normalized_loop_observable_integrable (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W V : R3 → ℝ} (hW : boundedField q.geometry W) (hV : boundedField q.geometry V) :
    Integrable (timePotential (N := J) W) (normalizedLoopMeasure q J V) := by
  let : IsProbabilityMeasure (normalizedLoopMeasure q J V) :=
    normalized_loop_probability q J hJ hg hZ hV
  apply Integrable.of_bound (measurable_timePotential hW).aestronglyMeasurable J
  filter_upwards [] with x
  have hb := AMM.TimePotentialBoundStatement_holds q.geometry W hW J x
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

theorem normalized_loop_time_mean (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W V : R3 → ℝ} (hW : boundedField q.geometry W) (hV : boundedField q.geometry V) :
    (∫ x, timePotential W x ∂normalizedLoopMeasure q J V) =
    ∫ t : ℝ, (∫ x, ∑ i : Fin J, W (x (clampTime t) i)
      ∂normalizedLoopMeasure q J V) ∂timeLaw := by
  let : IsProbabilityMeasure (normalizedLoopMeasure q J V) :=
    normalized_loop_probability q J hJ hg hZ hV
  let : IsProbabilityMeasure timeLaw := AMM.timeLaw_probability
  have hm : Measurable (fun p : Path J × ℝ =>
      ∑ i : Fin J, W (p.1 (clampTime p.2) i)) := by
    apply Finset.measurable_sum
    intro i _
    apply hW.1.comp
    have he : Continuous (fun p : Path J × ℝ => p.1 (clampTime p.2) i) := by
      unfold clampTime
      fun_prop
    exact he.measurable
  have hi : Integrable (fun p : Path J × ℝ => ∑ i : Fin J, W (p.1 (clampTime p.2) i))
      ((normalizedLoopMeasure q J V).prod timeLaw) := by
    apply Integrable.of_bound hm.aestronglyMeasurable J
    filter_upwards [] with p
    have hb := field_sum_bounds hW (p.1 (clampTime p.2))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  simp_rw [timePotential_eq hW]
  exact integral_integral_swap hi

theorem normalized_loop_time_insertion (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W : R3 → ℝ} (hW : boundedField q.geometry W) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ x, timePotential W x ∂normalizedLoopMeasure q J (fun y => u * W y)) =
      (∫⁻ x, ENNReal.ofReal (timePotential W x) *
        ENNReal.ofReal (Real.exp (beta q * u * timePotential W x))
          ∂loopMeasure q J).toReal /
      (fieldPartition q J (fun y => u * W y)).toReal := by
  have hV := boundedField_smul hW hu
  obtain ⟨hp, hf⟩ := hZ J hJ _ hV
  have hi := normalized_loop_observable_integrable q J hJ hg hZ hW hV
  rw [normalized_loop_density q J hV] at hi ⊢
  rw [normalized_density_expectation _
    (((measurable_timePotential hV).const_mul (beta q)).exp.ennreal_ofReal) hp.ne' hf.ne
    (measurable_timePotential hW)
    (fun x => (AMM.TimePotentialBoundStatement_holds q.geometry W hW J x).1) hi]
  simp only [timePotential_smul hW u, mul_assoc]

theorem physical_log_derivative_mean (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W : R3 → ℝ} (hW : boundedField q.geometry W) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun v => Real.log (fieldPartition q J (fun y => v * W y)).toReal)
      (beta q * ∫ x, timePotential W x ∂normalizedLoopMeasure q J (fun y => u * W y)) u := by
  rw [normalized_loop_time_insertion q J hJ hg hZ hW hu]
  simpa only [mul_div_assoc] using physical_log_derivative q J hJ hg hZ hW hu

theorem normalized_loop_initial_mean (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W V : R3 → ℝ} (hW : boundedField q.geometry W) (hV : boundedField q.geometry V) :
    (∫ x, ∑ i : Fin J, W (x zeroTime i) ∂normalizedLoopMeasure q J V) =
      ∫ X, ∑ i : Fin J, W (X i) ∂fieldEquilibrium q J V := by
  let : IsProbabilityMeasure (fieldEquilibrium q J V) := by
    simpa only [one_mul] using field_equilibrium_probability q J hJ hZ hV
      (u := 1) (by simp)
  have hi : Integrable (fun X : Start J => ∑ i : Fin J, W (X i))
      (fieldEquilibrium q J V) := by
    apply Integrable.of_bound (field_sum_measurable hW.1).aestronglyMeasurable J
    filter_upwards [] with X
    have hb := field_sum_bounds hW X
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  rw [← normalized_loop_initial q J hg hV] at hi ⊢
  exact (integral_map (ContinuousMap.measurable_eval zeroTime).aemeasurable
    hi.aestronglyMeasurable).symm

end SFLean.Full.W.AMM25
