module

public import SFLean.Full.Contrib.UFK16S.Moments
public import SFLean.W.UFK16S.LocalLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16S
open Contrib.BHYP Contrib.HFKA05 Contrib.UFK16S

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_le_of_inner_bound (v : H) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : H, ‖inner ℂ f v‖ ≤ C * ‖f‖) : ‖v‖ ≤ C := by
  have hh := h v
  have hsq : ‖v‖^2 ≤ C * ‖v‖ := by
    simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg v)] using hh
  by_contra hn
  have hp : C < ‖v‖ := lt_of_not_ge hn
  have hv : 0 < ‖v‖ := hC.trans_lt hp
  nlinarith [mul_lt_mul_of_pos_right hp hv]

theorem EuclideanFieldLocalDefectStatement_of_moments
    (hmoment : EuclideanLinearBridgeMomentStatement)
    (htaylor : EuclideanBridgeTaylorPairBoundStatement) :
    EuclideanFieldLocalDefectStatement := by
  intro ι _ _ κ hκ G hG V hV M hM hb P₀ P hp₀ he₀ hp he B g
  let A : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) :=
    fun t => ∫ s, HFKA05.duhamelAverage P₀ P₀ B g t s ∂Fix2.OP.timeLaw
  apply local_limit_of_quadratic_error (fun t => P₀ t g - P t g) A (B g) (M^2 * ‖g‖)
    (duhamelAverage_integral_tendsto he₀ he₀ le_rfl B g)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, M*t ≤ 1 := by
    have hlim : Tendsto (fun t : ℝ => M*t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        ((by fun_prop : Continuous (fun t : ℝ => M*t)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    exact (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ hh => hh.le
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht hMt
  have ht' : 0 < t := ht
  have hi := UFK.duhamelAverage_integrable he₀ he₀ B g t ht'
  have hv : ‖P₀ t g - P t g - t • A t‖ ≤ (M*t)^2 * ‖g‖ := by
    apply norm_le_of_inner_bound _ _ (by positivity)
    intro f
    have h₀ := hp₀ t ht' g f
    have h₁ := hp t ht' g f
    have h₂ := hmoment ι κ hκ G hG V hV M hM hb P₀ hp₀ he₀ f g t ht'
    have h₃ := htaylor ι κ hκ G hG V hV M hM hb f g t ht' hMt
    have hrem : (∫ z, kernelPair (euclideanLaw ι)
        (taylorRemainderKernel ι κ G V ⟨t, ht'⟩) g f z
        ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
        inner ℂ f (P t g) - inner ℂ f (P₀ t g) +
          (t : ℂ) * inner ℂ f (A t) := by
      have heq : kernelPair (euclideanLaw ι)
          (taylorRemainderKernel ι κ G V ⟨t, ht'⟩) g f = fun z =>
          kernelPair (euclideanLaw ι) (euclideanKernel ι κ G V ⟨t, ht'⟩) g f z -
          kernelPair (euclideanLaw ι) (euclideanKernel ι κ G (fun _ => 0) ⟨t, ht'⟩) g f z -
          kernelPair (euclideanLaw ι) (firstMomentKernel ι κ G V ⟨t, ht'⟩) g f z := by
        funext z
        simp only [kernelPair, taylorRemainderKernel]
        ring
      rw [heq]
      simp only []
      rw [integral_sub (f := fun z =>
          kernelPair (euclideanLaw ι) (euclideanKernel ι κ G V ⟨t, ht'⟩) g f z -
          kernelPair (euclideanLaw ι) (euclideanKernel ι κ G (fun _ => 0) ⟨t, ht'⟩) g f z)
          (h₁.1.sub h₀.1) h₂.1, integral_sub h₁.1 h₀.1,
        ← h₁.2, ← h₀.2, h₂.2, integral_inner hi f]
      dsimp only [A]
      ring
    have heq : inner ℂ f (P₀ t g - P t g - t • A t) =
        -(∫ z, kernelPair (euclideanLaw ι)
          (taylorRemainderKernel ι κ G V ⟨t, ht'⟩) g f z
          ∂((euclideanLaw ι).prod (euclideanLaw ι))) := by
      rw [hrem]
      have his : inner ℂ f (t • A t) = (t : ℂ) * inner ℂ f (A t) := by
        change (innerSL ℂ f) (t • A t) = _
        rw [ContinuousLinearMap.map_smul_of_tower]
        rfl
      simp only [inner_sub_right, his]
      ring
    rw [heq, norm_neg]
    calc
      _ ≤ (M*t)^2 * ‖f‖ * ‖g‖ := h₃.2
      _ = _ := by ring
  convert hv using 1 <;> ring

end SFLean.Full.W.UFK16S
