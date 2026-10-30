module

public import SFLean.Full.Normal.TrialNodes
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace SFLean.Full.W.NIX024

open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (n : ℕ) (L : Length) :
    torusLaw n L = (MeasureSpace.volume : Measure (Configuration n L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem eq_of_smooth_test_integrals {n : ℕ} {L : Length}
    {μ : Measure (Configuration n L)}
    (hμ : μ = (MeasureSpace.volume : Measure (Configuration n L)))
    (g h : Lp ℂ 2 μ)
    (htest : ∀ τ : Configuration n L → ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)) →
      (∫ Z, g Z * τ Z ∂μ) = ∫ Z, h Z * τ Z ∂μ) : g = h := by
  subst μ
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine (OAI.HardSphere.smoothAlgebra_toLp_dense n L).induction_on
    (p := fun w => inner ℂ w (g - h) = 0) (g - h)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro q
  have hq := htest (fun Z => conj (q.val Z)) (Complex.conjCLE.contDiff.comp q.property)
  have hinner (v : Lp ℂ 2 (MeasureSpace.volume : Measure (Configuration n L))) :
      inner ℂ (ContinuousMap.toLp 2
        (MeasureSpace.volume : Measure (Configuration n L)) ℂ q.val) v =
        ∫ Z, v Z * conj (q.val Z) ∂(MeasureSpace.volume : Measure (Configuration n L)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
      (MeasureSpace.volume : Measure (Configuration n L)) q.val] with Z hZ
    rw [hZ, RCLike.inner_apply]
  rw [inner_sub_right, hinner, hinner, hq, sub_self]

theorem WeakGradientUniqueStatement_holds : WeakGradientUniqueStatement := by
  intro n L f g h hg hh
  funext p
  apply eq_of_smooth_test_integrals (torusLaw_eq n L)
  intro τ hτ
  exact neg_injective (((hg.2 τ hτ p).2.2).symm.trans ((hh.2 τ hτ p).2.2))

theorem weakGradient_eq {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    {g : Direction n → TorusL2 n L} (hg : HasWeakGradient n L f g) :
    weakGradient n L f = g := by
  exact WeakGradientUniqueStatement_holds n L f _ g
    (Classical.epsilon_spec (show ∃ h, HasWeakGradient n L f h from ⟨g, hg⟩)) hg

theorem functionJet_eq {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    {g : Direction n → TorusL2 n L} (hg : HasWeakGradient n L f g) :
    functionJet n L f = makeJet (hg.1.toLp f) g := by
  simp only [functionJet, asL2, dite_eq_left hg.1, weakGradient_eq hg]

end SFLean.Full.W.NIX024
