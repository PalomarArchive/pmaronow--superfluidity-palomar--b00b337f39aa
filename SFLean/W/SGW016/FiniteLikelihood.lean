module

public import SFLean.W.SGW016.Transfer
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW016
open SFLean.Surgery

variable {I J Cell P Skel : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [MeasurableSpace P]

theorem sum_square_bound {A X : Type} [Fintype A] [MeasurableSpace X]
    (μ : Measure X) (f : A → X → ℝ≥0∞) (hf : ∀ a, Measurable (f a)) :
    (∫⁻ x, (∑ a, f a x) ^ 2 ∂μ) ≤
      (Fintype.card A : ℝ≥0∞) * ∑ a, ∫⁻ x, f a x ^ 2 ∂μ := by
  calc
    _ ≤ ∫⁻ x, (Fintype.card A : ℝ≥0∞) * ∑ a, f a x ^ 2 ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two, Finset.card_univ] using
        ENNReal.rpow_sum_le_const_mul_sum_rpow
        (s := Finset.univ) (f := fun a => f a x) (p := 2) (by norm_num)
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => (hf a).pow_const 2),
        lintegral_finsetSum _ (fun a _ => (hf a).pow_const 2)]

def likelihoodBound (G : CellGeom Cell) (D : RowData I J Cell ℕ)
    (p : ComparisonData) (a : ℕ) : ℝ≥0∞ :=
  (Fintype.card (Option (LabeledRoute G D a)) : ℝ≥0∞) *
    (1 + ∑ u : LabeledRoute G D a,
      ENNReal.ofReal (p.G ^ u.1.toRoute.cells.length *
        encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some u.1.toRoute))))

theorem likelihoodBound_ne_top (G : CellGeom Cell) (D : RowData I J Cell ℕ)
    (p : ComparisonData) (a : ℕ) : likelihoodBound G D p a ≠ ⊤ := by
  unfold likelihoodBound
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top⟩)

theorem likelihood_square_bound (G : CellGeom Cell) (D : RowData I J Cell ℕ)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData)
    (hg : GoodFiber G D F RM p) (hp : ComparisonParameters p)
    (hb : BallBound G p.Rint p.Cint) (a : ℕ) (Γ : Skel) :
    (∫⁻ x : State I J P, (likelihoodENN G D F RM a Γ x.matching x.paths) ^ 2 ∂F.μE) ≤
      likelihoodBound G D p a := by
  letI := B14.probability_mu F hg.1.2.2
  let f : Option (LabeledRoute G D a) → State I J P → ℝ≥0∞ :=
    fun u x => match u with
      | none => 1
      | some u => incoming D F RM u Γ x.matching x.paths
  have hf : ∀ u, Measurable (f u) := by
    intro u
    cases u with
    | none => exact measurable_const
    | some u => exact ((lem_surgery_reverse_final G D F RM p).2.1 hg a u Γ).1
  calc
    _ ≤ ∫⁻ x, (∑ u, f u x) ^ 2 ∂F.μE := by
      apply lintegral_mono
      intro x
      apply pow_le_pow_left₀ bot_le
      rw [Fintype.sum_option]
      change (1 - ∑ u : LabeledRoute G D a, u.R RM x.matching Γ) +
        (∑ u : LabeledRoute G D a, incoming D F RM u Γ x.matching x.paths) ≤ _
      exact add_le_add tsub_le_self le_rfl
    _ ≤ (Fintype.card (Option (LabeledRoute G D a)) : ℝ≥0∞) *
        ∑ u, ∫⁻ x, f u x ^ 2 ∂F.μE := sum_square_bound F.μE f hf
    _ ≤ likelihoodBound G D p a := by
      unfold likelihoodBound
      apply mul_le_mul_right
      rw [Fintype.sum_option]
      simp only [f, one_pow, lintegral_one, measure_univ]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro u _
      simpa only [Fiber.ip, Fiber.mean, pow_two] using
        (density_l2_final G D F RM p hg hp hb a u Γ).2.2.1

end SFLean.Full.W.SGW016
