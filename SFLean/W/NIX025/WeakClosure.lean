module

public import SFLean.W.NIX025.Support

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX025
open SFLean.Full.Operators SFLean.Full.Normal

theorem smooth_memLp {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => f (project n L Y))) :
    MemLp f 2 (torusLaw n L) :=
  continuous_memLp (OAI.HardSphere.continuous_of_continuous_lift hf.continuous)

theorem smooth_derivative_memLp {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => f (project n L Y)))
    (p : Direction n) : MemLp (torusDerivative n L f p) 2 (torusLaw n L) :=
  continuous_memLp (OAI.HardSphere.continuous_coordDerivative hf p)

theorem smooth_integral_parts {n : ℕ} {L : Length} {f τ : Configuration n L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => f (project n L Y)))
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) :
    (∫ Z, f Z * torusDerivative n L τ p Z ∂torusLaw n L) +
      (∫ Z, torusDerivative n L f p Z * τ Z ∂torusLaw n L) = 0 := by
  have hi : Integrable (fun Z => f Z * torusDerivative n L τ p Z) (torusLaw n L) :=
    (smooth_memLp hf).integrable_mul (smooth_derivative_memLp hτ p)
  have hj : Integrable (fun Z => τ Z * torusDerivative n L f p Z) (torusLaw n L) :=
    (smooth_memLp hτ).integrable_mul (smooth_derivative_memLp hf p)
  have hz : (∫ Z, torusDerivative n L (f * τ) p Z ∂torusLaw n L) = 0 := by
    rw [named_torusLaw_eq]
    exact OAI.HardSphere.integral_coordDerivative (hf.mul hτ) p
  have hprod : torusDerivative n L (f * τ) p =
      f * torusDerivative n L τ p + τ * torusDerivative n L f p :=
    OAI.HardSphere.coordDerivative_mul (hf.differentiable (by simp))
      (hτ.differentiable (by simp)) p
  rw [hprod] at hz
  simp only [Pi.add_apply, Pi.mul_apply] at hz
  rw [integral_add hi hj] at hz
  convert hz using 2
  exact integral_congr_ae (Eventually.of_forall fun Z => mul_comm _ _)

theorem inner_asL2_star {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) (g : Lp ℂ 2 μ) :
    inner ℂ (asL2 μ (fun x => star (f x))) g = ∫ x, g x * f x ∂μ := by
  have hs : MemLp (fun x => star (f x)) 2 μ := hf.star
  simp only [asL2, dif_pos hs, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, hx, starRingEnd_apply, star_star, mul_comm]

theorem distinguished_weak_gradient {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedDomain n L a) :
    HasWeakGradient (n + 1) L (⇑(scalar u)) (gradient u) := by
  refine ⟨Lp.memLp _, ?_⟩
  intro τ hτ p
  have ht := smooth_memLp hτ
  have hd := smooth_derivative_memLp hτ p
  refine ⟨(Lp.memLp (scalar u)).integrable_mul hd,
    (Lp.memLp (gradient u p)).integrable_mul ht, ?_⟩
  let t := asL2 (torusLaw (n + 1) L) (fun Z => star (τ Z))
  let d := asL2 (torusLaw (n + 1) L)
    (fun Z => star (torusDerivative (n + 1) L τ p Z))
  have hc : IsClosed {v : TorusJet (n + 1) L |
      inner ℂ d (scalar v) + inner ℂ t (gradient v p) = 0} :=
    isClosed_eq ((continuous_const.inner (PiLp.continuous_apply 2 _ none)).add
      (continuous_const.inner (PiLp.continuous_apply 2 _ (some p)))) continuous_const
  have hs : ∀ v ∈ distinguishedSmoothJets n L a,
      inner ℂ d (scalar v) + inner ℂ t (gradient v p) = 0 := by
    rintro v ⟨f, hf, _hc, _ha, _hperm, h0, hg, rfl⟩
    rw [inner_asL2_star hd, inner_asL2_star ht]
    change (∫ Z, h0.toLp f Z * torusDerivative (n + 1) L τ p Z
      ∂torusLaw (n + 1) L) +
      (∫ Z, (hg p).toLp (torusDerivative (n + 1) L f p) Z * τ Z
        ∂torusLaw (n + 1) L) = 0
    have he₁ : (∫ Z, h0.toLp f Z * torusDerivative (n + 1) L τ p Z
        ∂torusLaw (n + 1) L) =
        ∫ Z, f Z * torusDerivative (n + 1) L τ p Z ∂torusLaw (n + 1) L :=
      integral_congr_ae (h0.coeFn_toLp.mono fun Z hZ =>
        congrArg (fun c => c * torusDerivative (n + 1) L τ p Z) hZ)
    have he₂ : (∫ Z, (hg p).toLp (torusDerivative (n + 1) L f p) Z * τ Z
        ∂torusLaw (n + 1) L) =
        ∫ Z, torusDerivative (n + 1) L f p Z * τ Z ∂torusLaw (n + 1) L :=
      integral_congr_ae ((hg p).coeFn_toLp.mono fun Z hZ =>
        congrArg (fun c => c * τ Z) hZ)
    rw [he₁, he₂]
    exact smooth_integral_parts hf hτ p
  have he := closure_minimal hs hc hu
  change inner ℂ d (scalar u) + inner ℂ t (gradient u p) = 0 at he
  dsimp only [d, t] at he
  rw [inner_asL2_star hd, inner_asL2_star ht] at he
  exact eq_neg_iff_add_eq_zero.mpr he

theorem functionJet_weak_gradient {n : ℕ} {L : Length} {a : ℝ}
    {f : Configuration (n + 1) L → ℂ} (hf : MemLp f 2 (torusLaw (n + 1) L))
    (hd : functionJet (n + 1) L f ∈ distinguishedDomain n L a) :
    HasWeakGradient (n + 1) L f (weakGradient (n + 1) L f) := by
  have h := distinguished_weak_gradient hd
  have he : ⇑(scalar (functionJet (n + 1) L f)) =ᵐ[torusLaw (n + 1) L] f := by
    change asL2 (torusLaw (n + 1) L) f =ᵐ[torusLaw (n + 1) L] f
    simpa only [asL2, dif_pos hf] using hf.coeFn_toLp
  exact hasWeakGradient_of_ae he h

end SFLean.Full.W.NIX025
