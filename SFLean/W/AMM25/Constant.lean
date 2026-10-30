module

public import SFLean.W.AMM25.Response

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM25

theorem timePotential_const (J : ℕ) (c : ℝ) (x : Path J) :
    timePotential (fun _ => c) x = (J : ℝ) * c := by
  let : IsProbabilityMeasure timeLaw := AMM.timeLaw_probability
  simp [timePotential, nsmul_eq_mul, integrable_const]

theorem boundedField_const (g : Geometry) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    boundedField g (fun _ => c) := by
  refine ⟨measurable_const, fun _ => hc, ?_⟩
  cases g <;> simp

theorem loop_insertion_const (q : Parameters) (J : ℕ)
    (hg : IsOpen (physicalRegion q.geometry)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (u : ℝ) :
    (∫⁻ x, ENNReal.ofReal (timePotential (fun _ => c) x) *
      ENNReal.ofReal (Real.exp (beta q * u * timePotential (fun _ => c) x))
      ∂loopMeasure q J) =
    ∫⁻ X, ENNReal.ofReal (∑ _i : Fin J, c) * (J.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin J),
        fieldKernel q.geometry J (radius q) (beta q) (fun _ => u * c)
          X (fun i => X (π i)) ∂positionLaw q.geometry J := by
  have hW := boundedField_const q.geometry hc
  calc
    _ = ENNReal.ofReal ((J : ℝ) * c) * fieldPartition q J (fun _ => u * c) := by
      rw [show (fun x : Path J => ENNReal.ofReal (timePotential (fun _ => c) x) *
          ENNReal.ofReal (Real.exp (beta q * u * timePotential (fun _ => c) x))) =
        (fun x : Path J => ENNReal.ofReal ((J : ℝ) * c) *
          ENNReal.ofReal (Real.exp (beta q * u * timePotential (fun _ => c) x))) from
          funext fun x => by rw [timePotential_const J c x]]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, loop_laplace q J hg hW u]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        fieldPartition, mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]

theorem field_derivative_const (q : Parameters) (J : ℕ) (hJ : J ≤ q.N)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : CanonicalPositivityStatement q)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Integrable (fun _X : Start J => ∑ _i : Fin J, c)
      (fieldEquilibrium q J (fun _ => u * c)) ∧
    HasDerivWithinAt (fun v => Real.log (fieldPartition q J (fun _ => v * c)).toReal)
      (beta q * ∫ _X, ∑ _i : Fin J, c ∂fieldEquilibrium q J (fun _ => u * c))
      (Icc 0 1) u := by
  have hW := boundedField_const q.geometry hc
  refine ⟨field_sum_integrable q J hJ hZ hW hu, ?_⟩
  have hd := (physical_log_derivative q J hJ hg hZ hW hu).hasDerivWithinAt
    (s := Icc (0 : ℝ) 1)
  rw [loop_insertion_const q J hg hc u] at hd
  rw [endpoint_expectation q J hJ hg hZ hW hu]
  simpa only [mul_div_assoc] using hd

end SFLean.Full.W.AMM25
