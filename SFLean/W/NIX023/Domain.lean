module

public import SFLean.W.NIX023.Weak
public import SFLean.W.NIX023.Hilbert

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.NIX023

open SFLean.Full.Operators SFLean.Full.Normal

def distinguishedCore (n : ℕ) (L : Length) (a : ℝ) : Submodule ℂ (TorusJet (n + 1) L) where
  carrier := distinguishedSmoothJets n L a
  zero_mem' := by
    have hd (p : Direction (n + 1)) : torusDerivative (n + 1) L 0 p = 0 := by
      funext X
      simp [torusDerivative]
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp,
      MemLp.zero, fun p => ?_, ?_⟩
    · rw [hd]
      exact MemLp.zero
    · apply PiLp.ext
      intro p
      cases p <;> simp [makeJet, hd]
  add_mem' := by
    rintro u v ⟨f, hf, hcf, haf, hsf, hLf, hGf, rfl⟩
      ⟨g, hg, hcg, hag, hsg, hLg, hGg, rfl⟩
    have hd (p : Direction (n + 1)) : torusDerivative (n + 1) L (f + g) p =
        torusDerivative (n + 1) L f p + torusDerivative (n + 1) L g p := by
      funext X
      simp only [torusDerivative, Pi.add_apply]
      rw [fderiv_fun_add (hf.differentiable (by simp)).differentiableAt
        (hg.differentiable (by simp)).differentiableAt]
      rfl
    refine ⟨f + g, hf.add hg, hcf.add hcg,
      (tsupport_add _ _).trans (union_subset haf hag), ?_, hLf.add hLg, fun p => ?_, ?_⟩
    · intro σ X
      simp only [Pi.add_apply, hsf, hsg]
    · rw [hd]
      exact (hGf p).add (hGg p)
    · apply PiLp.ext
      intro p
      cases p <;> simp [makeJet, hd] <;> rfl
  smul_mem' := by
    rintro c u ⟨f, hf, hcf, haf, hsf, hLf, hGf, rfl⟩
    have hd (p : Direction (n + 1)) : torusDerivative (n + 1) L (c • f) p =
        c • torusDerivative (n + 1) L f p := by
      funext X
      simp only [torusDerivative, Pi.smul_apply]
      rw [fderiv_fun_const_smul (hf.differentiable (by simp)).differentiableAt c]
      rfl
    refine ⟨c • f, hf.const_smul c, hcf.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans haf, ?_,
      hLf.const_smul c, fun p => ?_, ?_⟩
    · intro σ X
      simp only [Pi.smul_apply, hsf]
    · rw [hd]
      exact (hGf p).const_smul c
    · apply PiLp.ext
      intro p
      cases p <;> simp [makeJet, hd] <;> rfl

def distinguishedSubmodule (n : ℕ) (L : Length) (a : ℝ) : Submodule ℂ (TorusJet (n + 1) L) :=
  (distinguishedCore n L a).topologicalClosure

theorem distinguishedSubmodule_carrier (n : ℕ) (L : Length) (a : ℝ) :
    (distinguishedSubmodule n L a : Set _) = distinguishedDomain n L a := rfl

theorem domain_weak_identity {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet (n + 1) L}
    (hu : u ∈ distinguishedDomain n L a) (τ : Configuration (n + 1) L → ℂ)
    (hτ : ContDiff ℝ ∞ (fun Y : Lift (n + 1) => τ (project (n + 1) L Y)))
    (p : Direction (n + 1)) :
    inner ℂ ((smooth_memLp hτ).star.toLp (star τ)) (gradient u p) +
      inner ℂ ((smooth_derivative_memLp hτ p).star.toLp
        (star (torusDerivative (n + 1) L τ p))) (scalar u) = 0 := by
  have hc : IsClosed {v : TorusJet (n + 1) L |
      inner ℂ ((smooth_memLp hτ).star.toLp (star τ)) (gradient v p) +
        inner ℂ ((smooth_derivative_memLp hτ p).star.toLp
          (star (torusDerivative (n + 1) L τ p))) (scalar v) = 0} := by
    exact isClosed_eq ((continuous_const.inner
      (PiLp.continuous_apply 2 (fun _ : Option (Direction (n + 1)) => TorusL2 (n + 1) L) (some p))).add
      (continuous_const.inner
        (PiLp.continuous_apply 2 (fun _ : Option (Direction (n + 1)) => TorusL2 (n + 1) L) none)))
      continuous_const
  apply closure_minimal ?_ hc hu
  rintro _ ⟨f, hf, _, _, _, hfm, hgm, rfl⟩
  change inner ℂ _ ((hgm p).toLp (torusDerivative (n + 1) L f p)) +
    inner ℂ _ (hfm.toLp f) = 0
  rw [inner_test_mul_toLp (smooth_memLp hτ) (hgm p),
    inner_test_mul_toLp (smooth_derivative_memLp hτ p) hfm]
  have he := (smooth_hasWeakGradient hf).2 τ hτ p |>.2.2
  rw [← inner_test_mul (smooth_memLp hτ),
    inner_test_mul_toLp (smooth_memLp hτ) (smooth_derivative_memLp hf p)] at he
  exact add_eq_zero_iff_eq_neg'.mpr he

theorem domain_hasWeakGradient {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet (n + 1) L}
    (hu : u ∈ distinguishedDomain n L a) :
    HasWeakGradient (n + 1) L (fun X => scalar u X) (gradient u) := by
  refine ⟨Lp.memLp _, ?_⟩
  intro τ hτ p
  refine ⟨integrable_test_mul (smooth_derivative_memLp hτ p) (scalar u),
    integrable_test_mul (smooth_memLp hτ) (gradient u p), ?_⟩
  have he := domain_weak_identity hu τ hτ p
  rw [inner_test_mul (smooth_memLp hτ), inner_test_mul (smooth_derivative_memLp hτ p)] at he
  exact eq_neg_of_add_eq_zero_right he

theorem functionJet_eq_domain {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet (n + 1) L}
    {f : Configuration (n + 1) L → ℂ}
    (hu : u ∈ distinguishedDomain n L a) (hf : MemLp f 2 (torusLaw (n + 1) L))
    (hs : scalar u = hf.toLp f) : functionJet (n + 1) L f = u := by
  have he : scalar u =ᵐ[torusLaw (n + 1) L] f := hs ▸ hf.coeFn_toLp
  have hg : HasWeakGradient (n + 1) L f (gradient u) := by
    refine ⟨hf, ?_⟩
    intro τ hτ p
    obtain ⟨hi, hj, h⟩ := (domain_hasWeakGradient hu).2 τ hτ p
    have hae : (fun Z => scalar u Z * torusDerivative (n + 1) L τ p Z)
        =ᵐ[torusLaw (n + 1) L] (fun Z => f Z * torusDerivative (n + 1) L τ p Z) :=
      he.mul (EventuallyEq.refl _ _)
    exact ⟨hi.congr hae, hj, (integral_congr_ae hae).symm.trans h⟩
  have hgrad : weakGradient (n + 1) L f = gradient u :=
    weak_gradient_unique (n + 1) L f _ _ (Classical.epsilon_spec ⟨_, hg⟩) hg
  unfold functionJet asL2
  rw [dif_pos hf, hgrad, ← hs]
  apply PiLp.ext
  intro p
  cases p <;> rfl

theorem bounded_core_limit {n : ℕ} {L : Length} {a : ℝ}
    (u : ℕ → TorusJet (n + 1) L) (hu : ∀ i, u i ∈ distinguishedSmoothJets n L a)
    (f : Configuration (n + 1) L → ℂ) (hf : MemLp f 2 (torusLaw (n + 1) L)) (C : ℝ)
    (hb : ∀ i, ‖u i‖ ≤ C)
    (hl : Tendsto (fun i => scalar (u i)) atTop (𝓝 (hf.toLp f))) :
    functionJet (n + 1) L f ∈ distinguishedDomain n L a := by
  let D := distinguishedSubmodule n L a
  letI := torusLaw_finite (n + 1) L
  letI : CompleteSpace D := isClosed_closure.completeSpace_coe
  letI : InnerProductSpace ℝ D := InnerProductSpace.rclikeToReal ℂ D
  let U : ℕ → D := fun i => ⟨u i, subset_closure (hu i)⟩
  let S : D →L[ℝ] TorusL2 (n + 1) L :=
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction (n + 1)) => TorusL2 (n + 1) L) none).comp
      D.subtypeL).restrictScalars ℝ
  obtain ⟨w, hw⟩ := bounded_preimage_limit S U (hf.toLp f) C hb hl
  have hm : (w : TorusJet (n + 1) L) ∈ distinguishedDomain n L a := w.property
  rw [functionJet_eq_domain hm hf hw]
  exact hm

end SFLean.Full.W.NIX023
