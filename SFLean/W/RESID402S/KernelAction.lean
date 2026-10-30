module

public import SFLean.W.RESID402S.Labelled
public import SFLean.W.RESID304.Convolution

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID402S
open Thermal.Energy Contrib

theorem invariant_ae {g : Geometry} {j : ℕ} (π : Equiv.Perm (Fin j))
    (f : Scalar g j) (hf : THW079.permutationCLM g π f = f) :
    (fun X => f (THW079.permuteConfig π X)) =ᵐ[configLaw g j] f := by
  have h := THW079.coe_permutationCLM g π f
  rw [hf] at h
  exact h.symm

theorem kernel_action_permute (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) (ht : 0 < t)
    (π : Equiv.Perm (Fin j)) (f : Scalar (CFD.energy q).geometry j)
    (hf : THW079.permutationCLM (CFD.energy q).geometry π f = f) (X : Config j) :
    (∫ Y, labelledKernel q r j W t (THW079.permuteConfig π X) Y * f Y
      ∂configLaw (CFD.energy q).geometry j) =
      ∫ Y, labelledKernel q r j W t X Y * f Y ∂configLaw (CFD.energy q).geometry j := by
  rw [← (THW079.permuteConfig_preserving (CFD.energy q).geometry π).integral_comp
    (OAI.HardSphere.permuteLift π).toHomeomorph.measurableEmbedding
    (fun Y => labelledKernel q r j W t (THW079.permuteConfig π X) Y * f Y)]
  have _hint := (RESID302.labelled_memLp q hp r j W hW t ht X).integrable_mul (Lp.memLp f)
  apply integral_congr_ae
  filter_upwards [invariant_ae π f hf] with Y hY
  rw [hY]
  congr 1
  exact congrArg Complex.ofReal (RESID304.containerKernel_permute q hp r j W hW t π X Y)

theorem action_invariant (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) (ht : 0 < t)
    (π : Equiv.Perm (Fin j)) (f F : Scalar (CFD.energy q).geometry j)
    (hf : THW079.permutationCLM (CFD.energy q).geometry π f = f)
    (hact : ∀ᵐ X ∂configLaw (CFD.energy q).geometry j,
      F X = ∫ Y, labelledKernel q r j W t X Y * f Y ∂configLaw (CFD.energy q).geometry j) :
    THW079.permutationCLM (CFD.energy q).geometry π F = F := by
  apply Lp.ext
  filter_upwards [THW079.coe_permutationCLM (CFD.energy q).geometry π F,
    (THW079.permuteConfig_preserving (CFD.energy q).geometry π).quasiMeasurePreserving.ae hact,
    hact] with X hco hperm hX
  exact hco.trans (hperm.trans ((kernel_action_permute q hp r j W hW t ht π f hf X).trans hX.symm))

/-- Averaging in the input variable leaves an invariant vector's action unchanged. -/
theorem average_action {G : Type} [Group G] [Fintype G]
    (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (t : ℝ) (ht : 0 < t) (φ : G →* Equiv.Perm (Fin j))
    (f : Scalar (CFD.energy q).geometry j)
    (hf : ∀ π, THW079.permutationCLM (CFD.energy q).geometry (φ π) f = f)
    (X : Config j) :
    (∫ Y, RESID304.average φ ((CFD23.containerFieldKernel q).labelled r j W t) X Y * f Y
      ∂configLaw (CFD.energy q).geometry j) =
      ∫ Y, labelledKernel q r j W t X Y * f Y ∂configLaw (CFD.energy q).geometry j := by
  let μ := configLaw (CFD.energy q).geometry j
  have hrow := RESID302.labelled_memLp q hp r j W hW t ht X
  have hi (π : G) : Integrable (fun Y => labelledKernel q r j W t X
      (THW079.permuteConfig (φ π) Y) * f Y) μ :=
    (hrow.comp_measurePreserving (THW079.permuteConfig_preserving (CFD.energy q).geometry
      (φ π))).integrable_mul (Lp.memLp f)
  have he (π : G) : (∫ Y, labelledKernel q r j W t X
      (THW079.permuteConfig (φ π) Y) * f Y ∂μ) =
      ∫ Y, labelledKernel q r j W t X Y * f Y ∂μ := by
    calc
      _ = ∫ Y, labelledKernel q r j W t X (THW079.permuteConfig (φ π) Y) *
          f (THW079.permuteConfig (φ π) Y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [invariant_ae (φ π) f (hf π)] with Y hY
        rw [hY]
      _ = _ := (THW079.permuteConfig_preserving (CFD.energy q).geometry (φ π)).integral_comp
        (OAI.HardSphere.permuteLift (φ π)).toHomeomorph.measurableEmbedding
        (fun Y => labelledKernel q r j W t X Y * f Y)
  have hsum (Y : Config j) :
      RESID304.average φ ((CFD23.containerFieldKernel q).labelled r j W t) X Y * f Y =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ π : G, labelledKernel q r j W t X (THW079.permuteConfig (φ π) Y) * f Y := by
    simp only [RESID304.average, labelledKernel, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, Finset.sum_mul, mul_assoc]
  simp_rw [hsum]
  rw [integral_const_mul, integral_finsetSum _ (fun π _ => hi π)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end SFLean.Full.W.RESID402S
