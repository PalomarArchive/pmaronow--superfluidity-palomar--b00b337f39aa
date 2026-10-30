module

public import SFLean.W.UFK10S.PeriodicGaussian

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK10S

open Operators Contrib.BHYP Contrib.HFKA

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem circleLaw_finite : IsFiniteMeasure (circleLaw L) := by
  unfold circleLaw
  rw [show realLebesgue = (MeasureTheory.volume : Measure ℝ) from rfl]
  infer_instance

def freePeriodicKernel (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) : ℝ :=
  ∏ i, (circleGaussian L (κ i * t.val) (x i) (y i)).toReal

omit [DecidableEq ι] in
theorem freePeriodicKernel_nonneg (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) : 0 ≤ freePeriodicKernel ι L κ t x y :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

omit [DecidableEq ι] in
theorem freePeriodicKernel_symm (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    freePeriodicKernel ι L κ t x y = freePeriodicKernel ι L κ t y x := by
  unfold freePeriodicKernel
  apply Finset.prod_congr rfl
  intro i _
  rw [circleGaussian_symm]

omit [DecidableEq ι] in
theorem freePeriodicKernel_integral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (x : Periodic ι L) :
    (∫ y, freePeriodicKernel ι L κ t x y ∂periodicLaw ι L) = 1 := by
  let := circleLaw_finite L
  unfold freePeriodicKernel periodicLaw
  rw [integral_fintype_prod_eq_prod
    (fun i y => (circleGaussian L (κ i * t.val) (x i) y).toReal)]
  calc
    _ = ∏ _i : ι, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      exact circleGaussian_integral L (κ i * t.val) (mul_pos (hκ i) t.property) (x i)
    _ = 1 := Finset.prod_const_one

theorem freePeriodicKernel_eq_lattice (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    freePeriodicKernel ι L κ t x y =
      (freeLatticeMass ι L κ t (WithLp.toLp 2 (periodicRepresentative ι L x))
        (WithLp.toLp 2 (periodicRepresentative ι L y))).toReal := by
  have hg (k : ι → ℤ) : gaussianDensity ι κ t
      (WithLp.toLp 2 (periodicRepresentative ι L x))
      (WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val*(k i : ℝ))) =
      ∏ i, lineGaussian (κ i * t.val)
        (circleRepresentative L (y i) - circleRepresentative L (x i) + L.val*(k i : ℝ)) := by
    unfold gaussianDensity lineGaussian
    apply Finset.prod_congr rfl
    intro i _
    change (4*Real.pi*κ i*t.val)^(-1/2 : ℝ) *
      Real.exp (-(circleRepresentative L (y i)+L.val*(k i : ℝ)-circleRepresentative L (x i))^2 /
        (4*κ i*t.val)) = _
    congr 2 <;> ring
  unfold freeLatticeMass
  simp_rw [hg, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    lineGaussian_nonneg (κ i * t.val) _ (mul_pos (hκ i) t.property).le)]
  rw [HFKA.lattice_product_sum_finite ι (fun i k => ENNReal.ofReal
    (lineGaussian (κ i*t.val)
      (circleRepresentative L (y i)-circleRepresentative L (x i)+L.val*(k:ℝ)))),
    ENNReal.toReal_prod]
  rfl

omit [DecidableEq ι] in
theorem measurable_freePeriodicKernel (κ : ι → ℝ) (t : Defs.Paths.Duration) :
    Measurable (fun z : Periodic ι L × Periodic ι L => freePeriodicKernel ι L κ t z.1 z.2) := by
  unfold freePeriodicKernel
  apply Finset.measurable_prod
  intro i _
  apply Measurable.ennreal_toReal
  unfold circleGaussian lineGaussian
  apply Measurable.tsum
  intro k
  have h₁ : Measurable (fun z : Periodic ι L × Periodic ι L =>
      circleRepresentative L (z.1 i)) :=
    (measurable_circleRepresentative L).comp ((measurable_pi_apply i).comp measurable_fst)
  have h₂ : Measurable (fun z : Periodic ι L × Periodic ι L =>
      circleRepresentative L (z.2 i)) :=
    (measurable_circleRepresentative L).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_const.mul ((h₂.sub h₁).add_const _ |>.pow_const 2 |>.neg |>.div_const _
    |>.exp)).ennreal_ofReal

theorem freePeriodicKernel_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, freePeriodicKernel ι L κ t x y ≤ C := by
  obtain ⟨C, hC, hb⟩ := HFKA06.freeLattice_cell_bound ι L κ hκ t
  refine ⟨C, hC, fun x y => ?_⟩
  rw [freePeriodicKernel_eq_lattice ι L κ hκ t]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb x y)).trans_eq
    (ENNReal.toReal_ofReal hC)

theorem periodicKernel_zero_le_free (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    ‖periodicKernel ι L κ G (fun _ => 0) t x y‖ ≤ freePeriodicKernel ι L κ t x y := by
  rw [HFKA06.periodicKernel_zero_eq ι L κ hκ G hG t, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    freePeriodicKernel_eq_lattice ι L κ hκ t]
  have hm := HFKA.periodicMass_le_free ι L κ hκ G hG (fun _ => 0) measurable_const 0
    (by intro _; simp) t x y
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hm
  exact ENNReal.toReal_mono (HFKA.FreeLatticeFinitenessStatement_holds ι L κ hκ t _ _) hm

end SFLean.Full.W.UFK10S
