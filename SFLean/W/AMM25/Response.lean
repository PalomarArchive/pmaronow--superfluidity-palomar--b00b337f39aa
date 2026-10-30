module

public import SFLean.W.AMM25.Native
public import SFLean.W.AMM25.Laplace

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM25

theorem field_sum_measurable {J : ℕ} {W : R3 → ℝ} (hW : Measurable W) :
    Measurable (fun X : Start J => ∑ i : Fin J, W (X i)) := by
  apply Finset.measurable_sum
  intro i _
  exact hW.comp (measurable_pi_apply i)

theorem field_sum_bounds {J : ℕ} {g : Geometry} {W : R3 → ℝ}
    (hW : boundedField g W) (X : Start J) :
    0 ≤ (∑ i : Fin J, W (X i)) ∧ (∑ i : Fin J, W (X i)) ≤ J := by
  refine ⟨Finset.sum_nonneg fun i _ => (hW.2.1 _).1, ?_⟩
  calc
    _ ≤ ∑ _i : Fin J, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hW.2.1 _).2
    _ = J := by simp

theorem field_equilibrium_probability (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hZ : CanonicalPositivityStatement q) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (fieldEquilibrium q J (fun y => u * W y)) := by
  obtain ⟨hp, hf⟩ := hZ J hJ _ (boundedField_smul hW hu)
  rw [fieldEquilibrium_diagonal]
  exact normalized_density_probability _ (diagonalWeight_integral q J _) hp.ne' hf.ne

theorem field_sum_integrable (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hZ : CanonicalPositivityStatement q) {W : R3 → ℝ}
    (hW : boundedField q.geometry W) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Integrable (fun X : Start J => ∑ i : Fin J, W (X i))
      (fieldEquilibrium q J (fun y => u * W y)) := by
  let : IsProbabilityMeasure (fieldEquilibrium q J (fun y => u * W y)) :=
    field_equilibrium_probability q J hJ hZ hW hu
  apply Integrable.of_bound (field_sum_measurable hW.1).aestronglyMeasurable J
  filter_upwards [] with X
  rw [Real.norm_eq_abs, abs_of_nonneg (field_sum_bounds hW X).1]
  exact (field_sum_bounds hW X).2

theorem endpoint_expectation (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W : R3 → ℝ} (hW : boundedField q.geometry W) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ X, ∑ i : Fin J, W (X i) ∂fieldEquilibrium q J (fun y => u * W y)) =
      (∫⁻ X, ENNReal.ofReal (∑ i : Fin J, W (X i)) * (J.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin J),
          fieldKernel q.geometry J (radius q) (beta q) (fun y => u * W y)
            X (fun i => X (π i)) ∂positionLaw q.geometry J).toReal /
      (fieldPartition q J (fun y => u * W y)).toReal := by
  obtain ⟨hp, hfin⟩ := hZ J hJ _ (boundedField_smul hW hu)
  have hFi := field_sum_integrable q J hJ hZ hW hu
  rw [fieldEquilibrium_diagonal] at hFi
  rw [fieldEquilibrium_diagonal,
    normalized_density_expectation _ (measurable_diagonalWeight q J hg hW u)
      hp.ne' hfin.ne (field_sum_measurable hW.1) (fun X => (field_sum_bounds hW X).1) hFi]
  simp only [diagonalWeight, mul_assoc]

theorem physical_log_derivative (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {W : R3 → ℝ} (hW : boundedField q.geometry W) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun v => Real.log (fieldPartition q J (fun y => v * W y)).toReal)
      (beta q * (∫⁻ x, ENNReal.ofReal (timePotential W x) *
        ENNReal.ofReal (Real.exp (beta q * u * timePotential W x))
          ∂loopMeasure q J).toReal /
        (fieldPartition q J (fun y => u * W y)).toReal) u := by
  have hzero : boundedField q.geometry (fun _ => 0) := by
    refine ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    cases q.geometry <;> simp
  let : IsFiniteMeasure (loopMeasure q J) :=
    ⟨by rw [loop_mass q J hg]; exact (hZ J hJ _ hzero).2⟩
  obtain ⟨hp, hf⟩ := hZ J hJ _ (boundedField_smul hW hu)
  have hb (x : Path J) := AMM.TimePotentialBoundStatement_holds q.geometry W hW J x
  have hh := bounded_log_laplace (loopMeasure q J) (measurable_timePotential hW)
    (fun x => (hb x).1) (fun x => (hb x).2) (beta q) u
    (by rwa [loop_laplace q J hg hW u]) (by rw [loop_laplace q J hg hW u]; exact hf.ne)
  simpa only [loop_laplace q J hg hW] using hh

theorem field_derivative_vacuum (q : Parameters) {W : R3 → ℝ}
    (_hW : boundedField q.geometry W) (_hZ : CanonicalPositivityStatement q)
    (u : ℝ) :
    Integrable (fun X : Start 0 => ∑ i : Fin 0, W (X i))
      (fieldEquilibrium q 0 (fun y => u * W y)) ∧
    HasDerivWithinAt (fun v => Real.log (fieldPartition q 0 (fun y => v * W y)).toReal)
      (beta q * ∫ X, ∑ i : Fin 0, W (X i)
        ∂fieldEquilibrium q 0 (fun y => u * W y)) (Icc 0 1) u := by
  refine ⟨by simp, ?_⟩
  simpa only [fieldPartition_vacuum, Fin.sum_univ_zero, integral_zero, mul_zero] using
    (hasDerivAt_const u (Real.log (fieldPartition q 0 (fun _ => 0)).toReal)).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)

theorem FieldDerivativeSupplyStatement_of_loopInsertion (h : LoopInsertionStatement) :
    SFLean.Full.Contrib.AMM.FieldDerivativeSupplyStatement := by
  intro q hq hZ J hJ W hW u hu
  let p := SFLean.Full.Contrib.SUPT.native q
  have hg : IsOpen (physicalRegion p.geometry) := isOpen_univ
  by_cases hzero : J = 0
  · subst J
    exact field_derivative_vacuum p hW hZ u
  refine ⟨field_sum_integrable p J hJ hZ hW hu, ?_⟩
  have hd := (physical_log_derivative p J hJ hg hZ hW hu).hasDerivWithinAt
    (s := Icc (0 : ℝ) 1)
  have hi := h q hq J (Nat.pos_of_ne_zero hzero) hJ W hW u hu
  rw [hi] at hd
  rw [endpoint_expectation p J hJ hg hZ hW hu]
  simpa only [mul_div_assoc] using hd

end SFLean.Full.W.AMM25
