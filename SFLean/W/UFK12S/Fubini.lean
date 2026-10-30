module

public import SFLean.W.UFK12S.Convolution
public import SFLean.Full.Contrib.UFK12S.ActionNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK12S
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths

theorem euclideanKernel_enorm {ι : Type} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι))
    (V : Euclidean ι → ℝ) (t : Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι κ G V t x y‖ₑ =
      ENNReal.ofReal (euclideanKernel ι κ G V t x y).re := by
  rw [← ofReal_norm]
  congr 1
  change ‖((euclideanKernel ι κ G V t x y).re : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (euclideanKernel_re_nonneg κ hκ G V t x y)]

theorem EuclideanFieldFubiniStatement_of_bridge_and_action
    (hbridge : EuclideanBridgeDisintegrationStatement)
    (hact : EuclideanFieldActionCarrierStatement) : EuclideanFieldFubiniStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hbound s t f x
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let K := euclideanKernel ι κ G V
  let N := fun u v w => ENNReal.ofReal (K u v w).re
  let F := fun q : Euclidean ι × Euclidean ι =>
    K s x q.1 * (K t q.1 q.2 * (f : EuclideanL2 ι) q.2)
  have hks := euclideanKernel_measurable κ hG V hV M hbound s
  have hkt := euclideanKernel_measurable κ hG V hV M hbound t
  have hleft : Measurable (fun y => K s x y) := hks.of_uncurry_left
  have hmF : Measurable F :=
    (hleft.comp measurable_fst).mul
      (hkt.mul ((Lp.stronglyMeasurable (f : EuclideanL2 ι)).measurable.comp measurable_snd))
  have hn (u : Duration) (v w : Euclidean ι) : ‖K u v w‖ₑ = N u v w :=
    euclideanKernel_enorm κ hκ G V u v w
  have hmass (z : Euclidean ι) :
      N (addDuration s t) x z = ∫⁻ y, N s x y * N t y z ∂euclideanLaw ι :=
    euclideanKernel_mass_convolution hbridge κ hκ hG V hV M hbound s t x z
  have he : (∫⁻ q, ‖F q‖ₑ ∂(euclideanLaw ι).prod (euclideanLaw ι)) =
      ∫⁻ z, ‖K (addDuration s t) x z * (f : EuclideanL2 ι) z‖ₑ ∂euclideanLaw ι := by
    rw [lintegral_prod_symm _ hmF.enorm.aemeasurable]
    apply lintegral_congr
    intro z
    simp only [F, enorm_mul, hn, ← mul_assoc]
    have hm : Measurable (fun y => N s x y * N t y z) :=
      (Complex.measurable_re.comp hks.of_uncurry_left).ennreal_ofReal.mul
        (Complex.measurable_re.comp hkt.of_uncurry_right).ennreal_ofReal
    rw [lintegral_mul_const _ hm, ← hmass]
  refine ⟨hmF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, he]
  exact (hasFiniteIntegral_iff_enorm.mp
    ((hact ι κ hκ G hG hzero V hV M hM hbound (addDuration s t) f).1 x).hasFiniteIntegral)

end SFLean.Full.W.UFK12S
