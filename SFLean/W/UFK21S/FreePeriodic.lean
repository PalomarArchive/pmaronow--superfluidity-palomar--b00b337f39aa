module

public import SFLean.W.UFK21S.CirclePeriodization
public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK21S

open Contrib.BHYP Contrib.HFKA

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

def freePeriodicMass (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (z : Periodic ι L × Periodic ι L) : ℝ≥0∞ :=
  freeLatticeMass ι L κ t (WithLp.toLp 2 (periodicRepresentative ι L z.1))
    (WithLp.toLp 2 (periodicRepresentative ι L z.2))

def freePeriodicDensity (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (z : Periodic ι L × Periodic ι L) : ℝ :=
  (freePeriodicMass ι L κ t z).toReal

theorem freePeriodicMass_product (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    freePeriodicMass ι L κ t (x,y) =
      ∏ i, circleGaussian L (κ i*t.val) (periodicRepresentative ι L x i) (y i) := by
  have hg (k : ι → ℤ) : gaussianDensity ι κ t
      (WithLp.toLp 2 (periodicRepresentative ι L x))
      (WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val * (k i : ℝ))) =
      ∏ i, scalarGaussian (κ i*t.val) (periodicRepresentative ι L x i)
        (circleRepresentative L (y i) + L.val * (k i : ℝ)) := by
    unfold gaussianDensity
    apply Finset.prod_congr rfl
    intro i _
    change (4*Real.pi*κ i*t.val)^(-1/2 : ℝ) *
      Real.exp (-(periodicRepresentative ι L y i + L.val*(k i : ℝ) -
        periodicRepresentative ι L x i)^2/(4*κ i*t.val)) = _
    unfold scalarGaussian circleRepresentative periodicRepresentative
    congr 2 <;> ring
  unfold freePeriodicMass freeLatticeMass
  simp_rw [hg, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    scalarGaussian_nonneg _ (mul_nonneg (hκ i).le t.property.le) _ _)]
  simpa only [circleGaussian] using HFKA.lattice_product_sum_finite ι
    (fun i k => ENNReal.ofReal (scalarGaussian (κ i*t.val)
      (periodicRepresentative ι L x i) (circleRepresentative L (y i) + L.val * (k : ℝ))))

theorem freePeriodicDensity_product (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    freePeriodicDensity ι L κ t (x,y) =
      ∏ i, (circleGaussian L (κ i*t.val) (periodicRepresentative ι L x i) (y i)).toReal := by
  rw [freePeriodicDensity, freePeriodicMass_product ι L κ hκ t, ENNReal.toReal_prod]

theorem measurable_freePeriodicDensity (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) : Measurable (freePeriodicDensity ι L κ t) := by
  have he : freePeriodicDensity ι L κ t = fun z : Periodic ι L × Periodic ι L =>
      ∏ i, (circleGaussian L (κ i*t.val) (periodicRepresentative ι L z.1 i) (z.2 i)).toReal := by
    funext z
    exact freePeriodicDensity_product ι L κ hκ t z.1 z.2
  rw [he]
  apply Finset.measurable_fun_prod
  intro i _
  exact ((measurable_circleGaussian L (κ i*t.val)).comp
    ((((measurable_pi_apply i).comp (HFKA06.measurable_periodicRepresentative ι L)).comp
      measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))).ennreal_toReal

theorem freePeriodicMass_symm (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    freePeriodicMass ι L κ t (x,y) = freePeriodicMass ι L κ t (y,x) := by
  unfold freePeriodicMass freeLatticeMass
  rw [← (Equiv.neg (ι → ℤ)).tsum_eq]
  apply tsum_congr
  intro k
  congr 1
  unfold gaussianDensity
  apply Finset.prod_congr rfl
  intro i _
  change (4*Real.pi*κ i*t.val)^(-1/2 : ℝ) *
      Real.exp (-(periodicRepresentative ι L y i + L.val*((-k) i : ℝ) -
        periodicRepresentative ι L x i)^2/(4*κ i*t.val)) =
    (4*Real.pi*κ i*t.val)^(-1/2 : ℝ) *
      Real.exp (-(periodicRepresentative ι L x i + L.val*(k i : ℝ) -
        periodicRepresentative ι L y i)^2/(4*κ i*t.val))
  congr 3
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

theorem freePeriodicDensity_symm (κ : ι → ℝ) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    freePeriodicDensity ι L κ t (x,y) = freePeriodicDensity ι L κ t (y,x) := by
  exact congrArg ENNReal.toReal (freePeriodicMass_symm ι L κ t x y)

theorem freePeriodicDensity_row (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (x : Periodic ι L) :
    (∫ y, freePeriodicDensity ι L κ t (x,y) ∂periodicLaw ι L) = 1 := by
  let := HFKA06.periodicLaw_finite ι L
  have hc : IsFiniteMeasure (Operators.circleLaw L) := by
    rw [OPW001.circleLaw_eq]
    infer_instance
  let := hc
  simp_rw [freePeriodicDensity_product ι L κ hκ t]
  rw [periodicLaw, integral_fintype_prod_eq_prod
    (fun i (y : AddCircle L.val) =>
      (circleGaussian L (κ i*t.val) (periodicRepresentative ι L x i) y).toReal)]
  simp_rw [circleGaussian_integral L _ (mul_pos (hκ _) t.property)]
  simp

theorem freePeriodicDensity_col (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) (y : Periodic ι L) :
    (∫ x, freePeriodicDensity ι L κ t (x,y) ∂periodicLaw ι L) = 1 := by
  simp_rw [freePeriodicDensity_symm ι L κ t]
  exact freePeriodicDensity_row ι L κ hκ t y

theorem freePeriodicDensity_bounded (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, freePeriodicDensity ι L κ t z ≤ C := by
  obtain ⟨C, hC, hb⟩ := HFKA06.freeLattice_cell_bound ι L κ hκ t
  refine ⟨C, hC, fun z => ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb z.1 z.2)).trans_eq
    (ENNReal.toReal_ofReal hC)

end SFLean.Full.W.UFK21S
