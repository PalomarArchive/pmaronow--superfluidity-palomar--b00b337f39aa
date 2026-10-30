module

public import SFLean.Full.Contrib.CC01.Rot.Inputs
public import SFLean.W.MGX119.KernelSupport
public import SFLean.W.MGX119.Carrier
public import SFLean.W.MGX120.KernelBound
public import SFLean.W.MGX071.KernelL2
public import SFLean.W.MGX104.BoundaryComposition

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

attribute [local irreducible] kernel

theorem transition_kernel (p : Problem) (hp : Valid p) (t : Duration) (f : Hilbert p) :
    ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      transition p t.val f X = ∫ Y, kernel p t X Y * f Y ∂Operators.torusLaw p.N p.M := by
  filter_upwards [MGX065.N16DisintegrationStatement_holds construction laws killing cell p hp t f]
    with X hX
  exact hX.2.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hout => by
    rw [MGX071.kernel_zero_right p t X Y hout, zero_mul])

theorem kernel_convolution_full (p : Problem) (hp : Valid p) (s t : Duration) (X Y : State p) :
    kernel p ⟨s.val + t.val, add_pos s.property t.property⟩ X Y =
      ∫ Z, kernel p s X Z * kernel p t Z Y ∂Operators.torusLaw p.N p.M := by
  by_cases hX : X ∈ p.domain
  · by_cases hY : Y ∈ p.domain
    · exact (MGX066.N17BridgeConvolutionStatement_holds bridgeAdd kernelBound borel cell
        p hp s t X Y hX hY).2.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun Z hout => by
          rw [MGX071.kernel_zero_right p s X Z hout, zero_mul])
    · simp only [MGX071.kernel_zero_right p _ _ Y hY, mul_zero, integral_zero]
  · simp only [MGX119.kernel_zero_left p _ X _ hX, zero_mul, integral_zero]

theorem positive_time_composition (p : Problem) (hp : Valid p) (s t : Duration) :
    transition p (s.val + t.val) = (transition p s.val).comp (transition p t.val) := by
  letI := MGX119.torusLaw_finite p
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨B, hB0, hB⟩ := MGX120.kernel_bound p hp s
  obtain ⟨C, hC0, hC⟩ := MGX120.kernel_bound p hp t
  have hmS := (kernelBound borel cell p hp s).1
  have hmT := (kernelBound borel cell p hp t).1
  have hf : Integrable (fun Y => ‖f Y‖) (Operators.torusLaw p.N p.M) :=
    ((Lp.memLp f).integrable (by norm_num)).norm
  apply Lp.ext
  filter_upwards [transition_kernel p hp ⟨s.val + t.val, add_pos s.property t.property⟩ f,
    transition_kernel p hp s (transition p t.val f)] with X hX hXs
  rw [ContinuousLinearMap.comp_apply, hX, hXs]
  have hprod : Integrable (fun z : State p × State p =>
      kernel p s X z.1 * kernel p t z.1 z.2 * f z.2)
      ((Operators.torusLaw p.N p.M).prod (Operators.torusLaw p.N p.M)) := by
    have hmajor : Integrable (fun z : State p × State p => (B * C) * ‖f z.2‖)
        ((Operators.torusLaw p.N p.M).prod (Operators.torusLaw p.N p.M)) :=
      (hf.comp_snd (Operators.torusLaw p.N p.M)).const_mul _
    apply hmajor.mono'
      (((hmS.comp (measurable_const.prodMk measurable_fst)).mul hmT).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖kernel p s X z.1 * kernel p t z.1 z.2 * f z.2‖ ≤ (B * C) * ‖f z.2‖
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hB X z.1) (hC z.1 z.2) (norm_nonneg _) hB0) (norm_nonneg _)
  calc
    _ = ∫ Y, (∫ Z, kernel p s X Z * kernel p t Z Y ∂Operators.torusLaw p.N p.M) * f Y
        ∂Operators.torusLaw p.N p.M := by simp_rw [kernel_convolution_full p hp s t]
    _ = ∫ Y, ∫ Z, kernel p s X Z * kernel p t Z Y * f Y
        ∂Operators.torusLaw p.N p.M ∂Operators.torusLaw p.N p.M := by
      simp_rw [integral_mul_const]
    _ = ∫ Z, ∫ Y, kernel p s X Z * kernel p t Z Y * f Y
        ∂Operators.torusLaw p.N p.M ∂Operators.torusLaw p.N p.M :=
      (integral_integral_swap hprod).symm
    _ = ∫ Z, kernel p s X Z * (∫ Y, kernel p t Z Y * f Y ∂Operators.torusLaw p.N p.M)
        ∂Operators.torusLaw p.N p.M := by simp_rw [mul_assoc, integral_const_mul]
    _ = _ := integral_congr_ae ((transition_kernel p hp t f).mono fun Z hZ => by rw [hZ])

theorem composition : N9SemigroupStatement := by
  intro _ _ p hp s t hs ht
  by_cases hs0 : s = 0
  · exact MGX104.semigroup_of_zero construction p hp s t hs ht (Or.inl hs0)
  by_cases ht0 : t = 0
  · exact MGX104.semigroup_of_zero construction p hp s t hs ht (Or.inr ht0)
  exact positive_time_composition p hp ⟨s, lt_of_le_of_ne hs (Ne.symm hs0)⟩
    ⟨t, lt_of_le_of_ne ht (Ne.symm ht0)⟩

end SFLean.Full.Contrib.CC01.Rot
