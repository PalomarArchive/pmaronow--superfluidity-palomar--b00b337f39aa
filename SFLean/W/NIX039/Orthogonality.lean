module

public import SFLean.W.NIX039.Regularity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX039
open SFLean.Full.Operators SFLean.Full.Normal

set_option maxHeartbeats 1000000 in
theorem normalized_fiber_orthogonality (hu : WeakGradientUniqueStatement)
    (hfiber : FiberDifferentiationStatement)
    {n : ℕ} {L : Length} {f : Configuration (n + 1) L → ℂ} {K : ℝ≥0}
    {g : Direction (n + 1) → TorusL2 (n + 1) L}
    (hf : LipschitzWith K f) (hg : HasWeakGradient (n + 1) L f g)
    (hunit : ∀ X, (∫ y, f (insert X y) * f (insert X y) ∂singleLaw L) = 1) :
    ∀ᵐ X ∂torusLaw n L, ∀ p : Direction n,
      Integrable (fun y => f (insert X y) * g (p.1.succ, p.2) (insert X y)) (singleLaw L) ∧
      (∫ y, f (insert X y) * g (p.1.succ, p.2) (insert X y) ∂singleLaw L) = 0 := by
  letI := singleLaw_finite L
  have hl : LipschitzWith K (fun Z => f (project (n + 1) L Z)) := by
    simpa only [mul_one, Function.comp_def] using hf.comp (project_lipschitz (n + 1) L)
  obtain ⟨C, hC⟩ := compact_mul_lipschitz hf hf
  have hCl : LipschitzWith C (fun Z => f (project (n + 1) L Z) * f (project (n + 1) L Z)) := by
    simpa only [mul_one, Function.comp_def] using hC.comp (project_lipschitz (n + 1) L)
  let G : Direction (n + 1) → TorusL2 (n + 1) L :=
    fun p => (torusDerivative_memLp hCl p).toLp (torusDerivative (n + 1) L (fun Z => f Z * f Z) p)
  have hG : HasWeakGradient (n + 1) L (fun Z => f Z * f Z) G := hasWeakGradient_classical hCl
  have hzero (p : Direction n) :
      ∀ᵐ X ∂torusLaw n L, (∫ y, G (p.1.succ, p.2) (insert X y) ∂singleLaw L) = 0 := by
    have hmean := (hfiber n L (fun Z => f Z * f Z) C G hC hG p).1
    have he : (fun X => ∫ y, f (insert X y) * f (insert X y) ∂singleLaw L) =
        (fun _ => (1 : ℂ)) := funext hunit
    rw [he] at hmean
    have hconst : LipschitzWith 0 (fun _ : Lift n => (1 : ℂ)) := LipschitzWith.const _
    have hz := weakGradient_eq_torusDerivative hu
      (n := n) (L := L) (f := fun _ => (1 : ℂ)) hconst hmean
    have hmem := gradient_fiber_integral_memLp hu hCl hG (p.1.succ, p.2)
    filter_upwards [hz, asL2_coe hmem] with X hX hJ
    have hp := hX p
    change asL2 (torusLaw n L) (fun X => ∫ y, G (p.1.succ, p.2) (insert X y)
      ∂singleLaw L) X = torusDerivative n L (fun _ => (1 : ℂ)) p X at hp
    rw [hJ] at hp
    simpa only [torusDerivative, fderiv_const_apply, ContinuousLinearMap.zero_apply] using hp
  have hprod : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ p,
      G p Z = (2 : ℂ) * (f Z * g p Z) := by
    filter_upwards [ae_lift_differentiable hf,
      weakGradient_eq_torusDerivative hu hl hg,
      weakGradient_eq_torusDerivative hu hCl hG] with Z hZ hgZ hGZ
    intro p
    rw [hGZ p, torusDerivative_mul hZ hZ p, ← hgZ p]
    ring
  filter_upwards [ae_all_iff.2 hzero, ae_insert hprod,
    gradient_fiber_memLp hu hl hg] with X hzeroX hprodX hmemX
  intro p
  have hfm : MemLp (fun y => f (insert X y)) 2 (singleLaw L) :=
    (hf.continuous.comp (continuous_id.finCons continuous_const)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi := hfm.integrable_mul (hmemX (p.1.succ, p.2))
  refine ⟨hi, ?_⟩
  have h := hzeroX p
  have he := integral_congr_ae (hprodX.mono fun y hy => hy (p.1.succ, p.2))
  rw [he, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem orbital_orthogonality (hu : WeakGradientUniqueStatement)
    (hfiber : FiberDifferentiationStatement) (hn : OrbitalNormalizationStatement)
    (hw : OrbitalWeakStatement) (n : ℕ) (L : Length) (a : ℝ)
    (ha : 0 < a) (he : exclusion n L a < 1) :
    ∀ᵐ X ∂torusLaw n L, ∀ p : Direction n,
      Integrable (fun y => (orbital n L a X y : ℂ) *
        orbitalGradient n L a (p.1.succ, p.2) (insert X y)) (singleLaw L) ∧
      (∫ y, (orbital n L a X y : ℂ) *
        orbitalGradient n L a (p.1.succ, p.2) (insert X y) ∂singleLaw L) = 0 := by
  obtain ⟨hweak, K, hK⟩ := hw n L a ha he
  have hunit (X : Configuration n L) :
      (∫ y, orbitalFunction n L a (insert X y) * orbitalFunction n L a (insert X y)
        ∂singleLaw L) = 1 := by
    simp only [orbitalFunction_insert]
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    simp only [← pow_two, (hn n L a ha he X).2.1, Complex.ofReal_one]
  simpa only [orbitalFunction_insert] using
    normalized_fiber_orthogonality hu hfiber hK hweak hunit

end SFLean.Full.W.NIX039
