module

public import SFLean.Full.Contrib.AMM.TraceLeaves

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  have hp : parallelepiped (Module.Basis.singleton Unit ℝ) = Icc (0:ℝ) 1 := by
    ext x
    simp only [parallelepiped, mem_image, Set.mem_pi, mem_univ, true_implies,
      Fintype.sum_unique, Module.Basis.singleton_apply, smul_eq_mul, mul_one]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu.1 (), hu.2 ()⟩
    · intro hx
      exact ⟨fun _ => x, ⟨fun _ => hx.1, fun _ => hx.2⟩, rfl⟩
  refine ⟨?_⟩
  rw [timeLaw, Measure.restrict_apply_univ, ← hp]
  exact (Module.Basis.singleton Unit ℝ).addHaar_self

theorem TimePotentialBoundStatement_holds : SFLean.Full.Contrib.AMM.TimePotentialBoundStatement := by
  intro g W hW N x
  let : IsProbabilityMeasure timeLaw := timeLaw_probability
  unfold timePotential
  split_ifs with hi
  · refine ⟨integral_nonneg (fun u => Finset.sum_nonneg fun i _ => (hW.2.1 _).1), ?_⟩
    calc
      _ ≤ ∫ _u, (N:ℝ) ∂timeLaw := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards [] with u
        calc
          _ ≤ ∑ i : Fin N, (1:ℝ) := Finset.sum_le_sum fun i _ => (hW.2.1 (x (clampTime u) i)).2
          _ = N := by simp
      _ = _ := by simp
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

theorem auxiliary_field_bound (h : TimePotentialBoundStatement) (g : Geometry)
    (A : Finset Site) (n : ℕ) (u : ℝ) (hu : 0 < u) (W : SFLean.Full.Defs.Paths.R3 → ℝ)
    (hW : boundedField g W) (y z : SFLean.Full.Defs.Paths.R3) :
    auxiliaryFieldKernel g A n u W y z ≤ ENNReal.ofReal (Real.exp u)*
      auxiliaryFieldKernel g A n u (fun _ => 0) y z := by
  unfold auxiliaryFieldKernel
  calc
    _ ≤ ∫⁻ _x in {w | ∀ a : SFLean.Full.Defs.Paths.Time, w a 0 ∈ neighborhood g A n},
        ENNReal.ofReal (Real.exp u) ∂freeBridge g 1 (3*u) (fun _ => y) (fun _ => z) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      simpa using mul_le_mul_of_nonneg_left (h g W hW 1 x).2 hu.le
    _ = _ := by simp [timePotential]

theorem CanonicalPaymentStatement_holds : SFLean.Full.Contrib.AMM.CanonicalPaymentStatement := by
  intro h a ha Ci _hCi A n J W hW hgap
  let q := SFLean.Full.Contrib.SUPT.native a.q
  have hb : 0 < beta q := inv_pos.mpr a.q.T.property
  let B := (J.factorial : ℝ≥0∞)⁻¹ * ∫⁻ X, ∑ π : Equiv.Perm (Fin J),
    ∏ i : Fin J, auxiliaryFieldKernel q.geometry A n (beta q) (fun _ => 0) (X i) (X (π i))
    ∂positionLaw q.geometry J
  have hi : (∫⁻ X, ∑ π : Equiv.Perm (Fin J),
      ∏ i : Fin J, auxiliaryFieldKernel q.geometry A n (beta q) W (X i) (X (π i))
        ∂positionLaw q.geometry J) ≤ ENNReal.ofReal (Real.exp (beta q*J))*
      (∫⁻ X, ∑ π : Equiv.Perm (Fin J),
        ∏ i : Fin J, auxiliaryFieldKernel q.geometry A n (beta q) (fun _ => 0) (X i) (X (π i))
          ∂positionLaw q.geometry J) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro X
    calc
      _ ≤ ∑ π : Equiv.Perm (Fin J), ∏ i : Fin J,
          (ENNReal.ofReal (Real.exp (beta q))*auxiliaryFieldKernel q.geometry A n (beta q)
            (fun _ => 0) (X i) (X (π i))) := by
        apply Finset.sum_le_sum
        intro π _
        exact Finset.prod_le_prod fun i _ => auxiliary_field_bound h q.geometry A n (beta q) hb W hW _ _
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (J:ℝ),
          Finset.mul_sum]
  have hpre : ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J)) *
      ENNReal.ofReal (Real.exp (-beta q*gap a.k q n*J)) *
      ENNReal.ofReal (Real.exp (beta q*J)) ≤
      ENNReal.ofReal (Real.exp (-beta q*(gap a.k q n/2)*J)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hgap n).1 (mul_nonneg hb.le (Nat.cast_nonneg J))
    nlinarith
  calc
    _ ≤ ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J)) *
        (ENNReal.ofReal (Real.exp (-beta q*gap a.k q n*J))*
          ENNReal.ofReal (Real.exp (beta q*J))*B) := by
      unfold idealCanonical
      dsimp only [B]
      convert mul_le_mul_right hi
        (ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J))*
          ENNReal.ofReal (Real.exp (-beta q*gap a.k q n*J))*(J.factorial : ℝ≥0∞)⁻¹) using 1 <;>
        (dsimp only [q]; ac_rfl)
    _ = (ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J))*
        ENNReal.ofReal (Real.exp (-beta q*gap a.k q n*J))*
          ENNReal.ofReal (Real.exp (beta q*J)))*B := by ac_rfl
    _ ≤ ENNReal.ofReal (Real.exp (-beta q*(gap a.k q n/2)*J))*B := mul_le_mul_left hpre B
    _ = _ := by unfold idealCanonical; dsimp only [B, q]; ac_rfl

end SFLean.Full.W.AMM
