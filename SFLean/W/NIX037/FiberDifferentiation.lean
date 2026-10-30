module

public import SFLean.W.NIX037.FiberMeasure
public import OAI.Analysis.HardSphere.PathBounds.ConfigurationTailLp

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX037
open SFLean.Full.Operators SFLean.Full.Normal

theorem tail_insert {n : ℕ} {L : Length} (X : Configuration n L) (y : Torus L) :
    tailConfiguration (insert X y) = X := by
  rfl

theorem smooth_tail_test {n : ℕ} {L : Length} {τ : Configuration n L → ℂ}
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y => τ (tailConfiguration (project (n + 1) L Y))) :=
  OAI.HardSphere.smooth_tail hτ

theorem derivative_tail_test {n : ℕ} {L : Length} {τ : Configuration n L → ℂ}
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) (Z : Configuration (n + 1) L) :
    torusDerivative (n + 1) L (fun Z => τ (tailConfiguration Z)) (p.1.succ, p.2) Z =
      torusDerivative n L τ p (tailConfiguration Z) :=
  congrFun (OAI.HardSphere.coordDerivative_tail_succ
    (hτ.differentiable (by simp)) p.1 p.2) Z

theorem fiber_pairing {n : ℕ} {L : Length}
    {f : Configuration (n + 1) L → ℂ} {τ : Configuration n L → ℂ}
    (hf : Integrable (fun Z => f Z * τ (tailConfiguration Z)) (torusLaw (n + 1) L)) :
    Integrable (fun X => (∫ y, f (insert X y) ∂singleLaw L) * τ X) (torusLaw n L) ∧
    (∫ Z, f Z * τ (tailConfiguration Z) ∂torusLaw (n + 1) L) =
      ∫ X, (∫ y, f (insert X y) ∂singleLaw L) * τ X ∂torusLaw n L := by
  let := finite_single L
  let := finite_torus n L
  constructor
  · simpa only [tail_insert, integral_mul_const] using
      (integrable_insert hf).integral_prod_left
  · simpa only [tail_insert, integral_mul_const] using integral_insert hf

theorem asL2_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : (fun x => asL2 μ f x) =ᵐ[μ] f := by
  unfold asL2
  rw [dite_eq_left hf]
  exact MemLp.coeFn_toLp hf

theorem fiber_weak_gradient {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ}
    {g : Direction (n + 1) → TorusL2 (n + 1) L}
    (hf : HasWeakGradient (n + 1) L f g) :
    HasWeakGradient n L (fun X => ∫ y, f (insert X y) ∂singleLaw L)
      (fun q => asL2 (torusLaw n L)
        (fun X => ∫ y, g (q.1.succ, q.2) (insert X y) ∂singleLaw L)) := by
  refine ⟨memLp_fiber hf.1, ?_⟩
  intro τ hτ p
  obtain ⟨hleft, hright, hid⟩ := hf.2 (fun Z => τ (tailConfiguration Z))
    (smooth_tail_test hτ) (p.1.succ, p.2)
  have hleft' : Integrable (fun Z => f Z * torusDerivative n L τ p (tailConfiguration Z))
      (torusLaw (n + 1) L) := by
    simpa only [derivative_tail_test hτ p] using hleft
  obtain ⟨hfl, hil⟩ := fiber_pairing hleft'
  obtain ⟨hfr, hir⟩ := fiber_pairing hright
  have hae := asL2_ae (memLp_fiber (Lp.memLp (g (p.1.succ, p.2))))
  have hmul : (fun X => asL2 (torusLaw n L)
      (fun X => ∫ y, g (p.1.succ, p.2) (insert X y) ∂singleLaw L) X * τ X) =ᵐ[torusLaw n L]
      (fun X => (∫ y, g (p.1.succ, p.2) (insert X y) ∂singleLaw L) * τ X) := by
    filter_upwards [hae] with X hX
    rw [hX]
  refine ⟨hfl, hfr.congr hmul.symm, ?_⟩
  rw [integral_congr_ae hmul, ← hir, ← hil]
  simpa only [derivative_tail_test hτ p] using hid

theorem FiberDifferentiationStatement_holds :
    SFLean.Full.Normal.FiberDifferentiationStatement := by
  intro n L f K g _ hf p
  exact ⟨fiber_weak_gradient hf,
    integrable_fiber_ae (Lp.memLp (g (p.1.succ, p.2)))⟩

end SFLean.Full.W.NIX037
