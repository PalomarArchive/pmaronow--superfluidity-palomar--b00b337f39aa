module

public import SFLean.Full.Normal.TrialNodes
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.NIX023

open SFLean.Full.Operators SFLean.Full.Normal

theorem torusLaw_eq (N : ℕ) (L : Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  have hc : circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
    unfold circleLaw
    have hr : realLebesgue = (MeasureSpace.volume : Measure ℝ) := rfl
    rw [hr, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq
  simp only [torusLaw, hc]
  rfl

theorem torusLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (torusLaw N L) := by
  rw [torusLaw_eq]
  infer_instance

theorem smooth_memLp {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift N => f (project N L Y))) :
    MemLp f 2 (torusLaw N L) := by
  letI := torusLaw_finite N L
  exact (OAI.HardSphere.continuous_of_continuous_lift hf.continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem smooth_derivative_memLp {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift N => f (project N L Y))) (p : Direction N) :
    MemLp (torusDerivative N L f p) 2 (torusLaw N L) := by
  letI := torusLaw_finite N L
  exact (OAI.HardSphere.continuous_coordDerivative hf p).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem inner_test {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : MemLp f 2 (torusLaw N L)) (u : TorusL2 N L) :
    inner ℂ (hf.toLp f) u = ∫ X, star (f X) * u X ∂torusLaw N L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with X hX
  rw [hX, RCLike.inner_apply]
  exact mul_comm _ _

theorem integrable_test {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : MemLp f 2 (torusLaw N L)) (u : TorusL2 N L) :
    Integrable (fun X => star (f X) * u X) (torusLaw N L) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) u).congr
  filter_upwards [hf.coeFn_toLp] with X hX
  rw [hX, RCLike.inner_apply]
  exact mul_comm _ _

theorem inner_test_mul {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : MemLp f 2 (torusLaw N L)) (u : TorusL2 N L) :
    inner ℂ (hf.star.toLp (star f)) u = ∫ X, u X * f X ∂torusLaw N L := by
  rw [inner_test]
  simp only [Pi.star_apply, star_star, mul_comm]

theorem integrable_test_mul {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : MemLp f 2 (torusLaw N L)) (u : TorusL2 N L) :
    Integrable (fun X => u X * f X) (torusLaw N L) := by
  simpa only [Pi.star_apply, star_star, mul_comm] using integrable_test hf.star u

theorem inner_test_mul_toLp {N : ℕ} {L : Length} {f g : Configuration N L → ℂ}
    (hf : MemLp f 2 (torusLaw N L)) (hg : MemLp g 2 (torusLaw N L)) :
    inner ℂ (hf.star.toLp (star f)) (hg.toLp g) = ∫ X, g X * f X ∂torusLaw N L := by
  rw [inner_test_mul hf]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with X hX
  rw [hX]

theorem smooth_dense (N : ℕ) (L : Length) :
    DenseRange (fun f : OAI.HardSphere.smoothAlgebra N L =>
      (smooth_memLp f.property).toLp f.val) := by
  letI := torusLaw_finite N L
  letI : BorelSpace (Torus L) := Pi.borelSpace
  letI : BorelSpace (Configuration N L) := Pi.borelSpace
  change DenseRange (fun f : OAI.HardSphere.smoothAlgebra N L =>
    ContinuousMap.toLp 2 (torusLaw N L) ℂ f.val)
  exact (ContinuousMap.toLp_denseRange ℂ (torusLaw N L) ℂ (by norm_num)).comp
    (OAI.HardSphere.smoothAlgebra_dense N L).denseRange_val
    (ContinuousMap.toLp 2 (torusLaw N L) ℂ).continuous

theorem weak_gradient_unique : WeakGradientUniqueStatement := by
  intro N L f g h hg hh
  funext p
  apply ext_inner_left ℂ
  intro u
  refine (smooth_dense N L).induction_on u
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro τ
  have hτ : ContDiff ℝ ∞ (fun Y : Lift N => star (τ.val (project N L Y))) :=
    Complex.conjCLE.contDiff.comp τ.property
  have he := (hg.2 (fun X => star (τ.val X)) hτ p).2.2.symm.trans
    ((hh.2 (fun X => star (τ.val X)) hτ p).2.2)
  have he' : (∫ X, g p X * star (τ.val X) ∂torusLaw N L) =
      ∫ X, h p X * star (τ.val X) ∂torusLaw N L := neg_injective he
  change inner ℂ ((smooth_memLp τ.property).toLp τ.val) (g p) =
    inner ℂ ((smooth_memLp τ.property).toLp τ.val) (h p)
  rw [inner_test, inner_test]
  simpa only [mul_comm] using he'

theorem smooth_hasWeakGradient {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift N => f (project N L Y))) :
    HasWeakGradient N L f
      (fun p => (smooth_derivative_memLp hf p).toLp (torusDerivative N L f p)) := by
  refine ⟨smooth_memLp hf, ?_⟩
  intro τ hτ p
  have hi : Integrable (fun X => f X * torusDerivative N L τ p X) (torusLaw N L) := by
    letI := torusLaw_finite N L
    exact ((OAI.HardSphere.continuous_of_continuous_lift hf.continuous).mul
      (OAI.HardSphere.continuous_coordDerivative hτ p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun X => torusDerivative N L f p X * τ X) (torusLaw N L) := by
    letI := torusLaw_finite N L
    exact ((OAI.HardSphere.continuous_coordDerivative hf p).mul
      (OAI.HardSphere.continuous_of_continuous_lift hτ.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hae : (fun X => (smooth_derivative_memLp hf p).toLp (torusDerivative N L f p) X * τ X)
      =ᵐ[torusLaw N L] (fun X => torusDerivative N L f p X * τ X) := by
    filter_upwards [MemLp.coeFn_toLp (smooth_derivative_memLp hf p)] with X hX
    rw [hX]
  refine ⟨hi, hj.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  have hc : ContDiff ℝ ∞ (fun Y : Lift N => star (f (project N L Y))) :=
    Complex.conjCLE.contDiff.comp hf
  have he := OAI.HardSphere.integral_integration_by_parts
    (f := fun X => star (f X)) (g := τ) hc hτ p
  have hd : torusDerivative N L (fun X => star (f X)) p =
      fun X => star (torusDerivative N L f p X) :=
    OAI.HardSphere.coordDerivative_conj (hf.differentiable (by simp)) p
  change (∫ X, star (star (f X)) * torusDerivative N L τ p X) +
    (∫ X, star (torusDerivative N L (fun X => star (f X)) p X) * τ X) = 0 at he
  rw [hd] at he
  simp only [star_star] at he
  rw [← torusLaw_eq N L] at he
  exact eq_neg_of_add_eq_zero_left he

theorem selected_smooth_gradient {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift N => f (project N L Y))) :
    weakGradient N L f =
      fun p => (smooth_derivative_memLp hf p).toLp (torusDerivative N L f p) := by
  have hg := smooth_hasWeakGradient hf
  exact weak_gradient_unique N L f _ _ (Classical.epsilon_spec ⟨_, hg⟩) hg

theorem smooth_functionJet_mem {n : ℕ} {L : Length} {a : ℝ}
    {f : Configuration (n + 1) L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift (n + 1) => f (project (n + 1) L Y)))
    (hs : tsupport f ⊆ torusAllowed (n + 1) L a)
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) Z, f (oldPermute σ Z) = f Z) :
    functionJet (n + 1) L f ∈ distinguishedDomain n L a := by
  apply subset_closure
  refine ⟨f, hf, HasCompactSupport.of_compactSpace _, hs, hσ,
    smooth_memLp hf, smooth_derivative_memLp hf, ?_⟩
  unfold functionJet asL2
  rw [dif_pos (smooth_memLp hf), selected_smooth_gradient hf]

end SFLean.Full.W.NIX023
