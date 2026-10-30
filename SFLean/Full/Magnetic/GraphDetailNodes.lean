module

public import SFLean.Full.Magnetic.GraphNodes

@[expose] public section

/-! Second split of the phase reflection step, before its scalar quadratic estimate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def N13SurvivingPhaseMomentStatement : Prop :=
  N7FreeMomentStatement → N8ConstructionStatement → ∀ p, Valid p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (u : Hilbert p) (h : ℝ), 0 < h → h ≤ 1 →
      let f := (survival (bufferedProblem p n)).indicator (fun x : Path p =>
        (inner ℝ p.field (pathArea p x))^2 * ‖u (x Paths.zeroTime)‖^2)
      Integrable f (freeLaw p h) ∧ (∫ x, f x ∂freeLaw p h) ≤ C*h*‖u‖^2

def N13LinearPhaseComparisonStatement : Prop :=
  N13SurvivingPhaseMomentStatement → N7FreeMomentStatement → N8ConstructionStatement →
  ∀ p, Regular p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n (u : Hilbert p) (h : ℝ), 0 < h → h ≤ 1 →
    0 ≤ heatDefect p h u ∧
    heatDefect p h u ≤ 2*magneticDefect (bufferedProblem p n) h u + C*h*‖u‖^2 +
      Real.sqrt (C*h*‖u‖^2 * heatDefect p h u)

theorem phaseReflectionFromLinear (hphase : N13SurvivingPhaseMomentStatement)
    (hlinear : N13LinearPhaseComparisonStatement) : N13PhaseReflectionStatement := by
  intro h7 h8 p hp
  obtain ⟨C, hC, hcompare⟩ := hlinear hphase h7 h8 p hp
  refine ⟨3*C, by positivity, ?_⟩
  intro n u h hh hh1
  obtain ⟨hx, hraw⟩ := hcompare n u h hh hh1
  have hq : 0 ≤ C*h*‖u‖^2 := by positivity
  have hprod := sq_nonneg (Real.sqrt (C*h*‖u‖^2) - Real.sqrt (heatDefect p h u))
  have hsq := Real.sq_sqrt hq
  have hxsq := Real.sq_sqrt hx
  have hamgm : 2 * Real.sqrt (C*h*‖u‖^2 * heatDefect p h u) ≤ C*h*‖u‖^2 + heatDefect p h u := by
    rw [Real.sqrt_mul hq]
    nlinarith only [hprod, hsq, hxsq]
  nlinarith only [hraw, hamgm]

end SFLean.Full.Magnetic
