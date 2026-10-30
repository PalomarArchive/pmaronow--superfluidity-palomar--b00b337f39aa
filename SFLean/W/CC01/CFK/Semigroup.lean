module

public import SFLean.W.CC01.CFK.Transition

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

attribute [local irreducible] Fix2.OP.containerKernelMass Paths.euclideanBridge

theorem kernel_integrable (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t) (X : Ambient N) :
    Integrable (Fix2.OP.containerKernel N U a t X) (ambientLaw N) := by
  have hi := F2OP008.containerSpace_integrable N U a hU hb
    ⟨(CDT.row_memLp N U a hU hb t ht X).toLp _,
      CDT.row_mem_space N U a hU hb t ht X⟩
  exact hi.congr (CDT.row_memLp N U a hU hb t ht X).coeFn_toLp

theorem kernel_convolution (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (X Z : Ambient N) :
    (∫ Y, Fix2.OP.containerKernel N U a s X Y *
      Fix2.OP.containerKernel N U a t Y Z ∂ambientLaw N) =
        Fix2.OP.containerKernel N U a (s + t) X Z := by
  have hm : Measurable (fun Y => Fix2.OP.containerKernelMass N U a ⟨s, hs⟩ X Y *
      Fix2.OP.containerKernelMass N U a ⟨t, ht⟩ Y Z) :=
    ((F2OP008.measurable_containerKernelMass N U a hU ⟨s, hs⟩).comp
    (measurable_const.prodMk measurable_id)).mul
      ((F2OP008.measurable_containerKernelMass N U a hU ⟨t, ht⟩).comp
        (measurable_id.prodMk measurable_const))
  have hf : ∀ᵐ Y ∂ambientLaw N,
      Fix2.OP.containerKernelMass N U a ⟨s, hs⟩ X Y *
        Fix2.OP.containerKernelMass N U a ⟨t, ht⟩ Y Z < ⊤ :=
    Filter.Eventually.of_forall fun Y => ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (F2OP008.ContainerKernelFiniteStatementV2_holds N U a _ X Y))
      (lt_top_iff_ne_top.mpr (F2OP008.ContainerKernelFiniteStatementV2_holds N U a _ Y Z))
  simp only [Fix2.OP.containerKernel, dite_eq_left hs, dite_eq_left ht,
    dite_eq_left (add_pos hs ht), ← Complex.ofReal_mul, ← ENNReal.toReal_mul]
  rw [integral_complex_ofReal, integral_toReal hm.aemeasurable hf, CDT.mass_split N U a hU]
  rfl

theorem kernel_triple_integrable (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (f : containerSpace N U a) (X : Ambient N) :
    Integrable (fun z : Ambient N × Ambient N =>
      Fix2.OP.containerKernel N U a s X z.1 *
        (Fix2.OP.containerKernel N U a t z.1 z.2 * (f : ContainerL2 N) z.2))
      ((ambientLaw N).prod (ambientLaw N)) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hi := (kernel_integrable N U a hU hb s hs X).mul_prod
    (F2OP008.containerSpace_integrable N U a hU hb f)
  have hk := (F2OP008.measurable_containerKernel N U a hU t).aestronglyMeasurable
    (μ := (ambientLaw N).prod (ambientLaw N))
  convert hi.mul_bdd hk (Filter.Eventually.of_forall fun z =>
    F2OP008.norm_containerKernel_le N U a t ht z.1 z.2) using 1
  funext z
  ring

theorem action_comp (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (f : containerSpace N U a) :
    action N U a hU hb (s + t) (add_pos hs ht) f =
      action N U a hU hb s hs (action N U a hU hb t ht f) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [action_ae N U a hU hb (s + t) (add_pos hs ht) f,
    action_ae N U a hU hb s hs (action N U a hU hb t ht f)] with X hst hcomp
  rw [hst, hcomp]
  symm
  calc
    _ = ∫ Y, Fix2.OP.containerKernel N U a s X Y *
        (∫ Z, Fix2.OP.containerKernel N U a t Y Z * (f : ContainerL2 N) Z
          ∂ambientLaw N) ∂ambientLaw N := by
      apply integral_congr_ae
      filter_upwards [action_ae N U a hU hb t ht f] with Y hY
      rw [hY]
    _ = ∫ Y, ∫ Z, Fix2.OP.containerKernel N U a s X Y *
        (Fix2.OP.containerKernel N U a t Y Z * (f : ContainerL2 N) Z)
          ∂ambientLaw N ∂ambientLaw N := by simp_rw [integral_const_mul]
    _ = ∫ Z, ∫ Y, Fix2.OP.containerKernel N U a s X Y *
        (Fix2.OP.containerKernel N U a t Y Z * (f : ContainerL2 N) Z)
          ∂ambientLaw N ∂ambientLaw N :=
      integral_integral_swap (kernel_triple_integrable N U a hU hb s t hs ht f X)
    _ = ∫ Z, (∫ Y, Fix2.OP.containerKernel N U a s X Y *
        Fix2.OP.containerKernel N U a t Y Z ∂ambientLaw N) *
          (f : ContainerL2 N) Z ∂ambientLaw N := by
      simp_rw [← mul_assoc, integral_mul_const]
    _ = _ := by simp_rw [kernel_convolution N U a hU s t hs ht]

theorem transition_add (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transition N U a hU hb (s + t) =
      (transition N U a hU hb s).comp (transition N U a hU hb t) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · rw [zero_add, transition_zero]
    rfl
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [add_zero, transition_zero]
    rfl
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply, transition_pos N U a hU hb _ hs,
    transition_pos N U a hU hb _ ht, transition_pos N U a hU hb _ (add_pos hs ht)]
  exact action_comp N U a hU hb s t hs ht f

end SFLean.Full.W.CC01.CFK
