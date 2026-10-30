module

public import SFLean.W.CC01.CDT.KernelLaws
public import SFLean.W.OPW010.CarrierDensity
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.CDT

theorem supported_memLp (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (f : Ambient N → ℂ)
    (hf : AEStronglyMeasurable f (ambientLaw N)) (C : ℝ)
    (hC : ∀ X, ‖f X‖ ≤ C)
    (hz : ∀ X, X ∉ containerAllowed N U a → f X = 0) :
    MemLp f 2 (ambientLaw N) := by
  let S := containerAllowed N U a
  have hS : MeasurableSet S := (F2OP008.containerAllowed_isOpen N U a hU).measurableSet
  let : IsFiniteMeasure ((ambientLaw N).restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      F2OP008.containerAllowed_measure_lt_top N U a hb⟩
  have hr : MemLp f 2 ((ambientLaw N).restrict S) :=
    MemLp.of_bound hf.restrict C (Filter.Eventually.of_forall hC)
  have hi : MemLp (S.indicator f) 2 (ambientLaw N) :=
    (memLp_indicator_iff_restrict hS).mpr hr
  apply (memLp_congr_ae ?_).mp hi
  apply Filter.Eventually.of_forall
  intro X
  by_cases hX : X ∈ S
  · exact indicator_of_mem hX f
  · rw [indicator_of_notMem hX, hz X hX]

theorem row_memLp (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (X : Ambient N) : MemLp (Fix2.OP.containerKernel N U a t X) 2 (ambientLaw N) :=
  supported_memLp N U a hU hb _
    ((F2OP008.measurable_containerKernel N U a hU t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Paths.endpointWeight N ⟨t, ht⟩ 0 0).toReal
    (F2OP008.norm_containerKernel_le N U a t ht X)
    (kernel_zero_right N U a hU t X)

theorem row_mem_space (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (X : Ambient N) :
    (row_memLp N U a hU hb t ht X).toLp (Fix2.OP.containerKernel N U a t X) ∈
      containerSpace N U a := by
  change _ ∈ (containerSpace N U a : Set (ContainerL2 N))
  rw [OPW010.ContainerCarrierDensityStatement_holds N U a hU]
  constructor
  · filter_upwards [(row_memLp N U a hU hb t ht X).coeFn_toLp] with Y hY
    intro hout
    exact hY.trans (kernel_zero_right N U a hU t X Y hout)
  · intro σ
    filter_upwards [(row_memLp N U a hU hb t ht X).coeFn_toLp,
      (OPW010.permutation_preserves σ).quasiMeasurePreserving.ae_eq_comp
        (row_memLp N U a hU hb t ht X).coeFn_toLp] with Y hY hp
    exact hp.trans ((kernel_permute_right N U a hU t σ X Y).trans hY.symm)

theorem kernel_mul_integrable (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) (X : Ambient N) :
    Integrable (fun Y => Fix2.OP.containerKernel N U a t X Y *
      (f : ContainerL2 N) Y) (ambientLaw N) := by
  have hk : AEStronglyMeasurable (Fix2.OP.containerKernel N U a t X) (ambientLaw N) :=
    ((F2OP008.measurable_containerKernel N U a hU t).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (μ := ambientLaw N)
  simpa only [mul_comm] using
    (F2OP008.containerSpace_integrable N U a hU hb f).mul_bdd hk
      (Filter.Eventually.of_forall (F2OP008.norm_containerKernel_le N U a t ht X))

theorem action_memLp (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) :
    MemLp (fun X => ∫ Y, Fix2.OP.containerKernel N U a t X Y *
      (f : ContainerL2 N) Y ∂ambientLaw N) 2 (ambientLaw N) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  let C := (Paths.endpointWeight N ⟨t, ht⟩ 0 0).toReal
  have hm : StronglyMeasurable (fun z : Ambient N × Ambient N =>
      Fix2.OP.containerKernel N U a t z.1 z.2 * (f : ContainerL2 N) z.2) :=
    ((F2OP008.measurable_containerKernel N U a hU t).mul
      ((Lp.stronglyMeasurable (f : ContainerL2 N)).measurable.comp
        measurable_snd)).stronglyMeasurable
  apply supported_memLp N U a hU hb _ hm.integral_prod_right'.aestronglyMeasurable
    (C * ∫ Y, ‖(f : ContainerL2 N) Y‖ ∂ambientLaw N)
  · intro X
    calc
      _ ≤ ∫ Y, C * ‖(f : ContainerL2 N) Y‖ ∂ambientLaw N :=
        norm_integral_le_of_norm_le
          ((F2OP008.containerSpace_integrable N U a hU hb f).norm.const_mul C)
          (Filter.Eventually.of_forall fun Y => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (F2OP008.norm_containerKernel_le N U a t ht X Y) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  · intro X hout
    simp only [kernel_zero_left N U a t X _ hout, zero_mul, integral_zero]

theorem action_mem_space (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) :
    (action_memLp N U a hU hb t ht f).toLp _ ∈ containerSpace N U a := by
  change _ ∈ (containerSpace N U a : Set (ContainerL2 N))
  rw [OPW010.ContainerCarrierDensityStatement_holds N U a hU]
  constructor
  · filter_upwards [(action_memLp N U a hU hb t ht f).coeFn_toLp] with X hX
    intro hout
    rw [hX]
    simp only [kernel_zero_left N U a t X _ hout, zero_mul, integral_zero]
  · intro σ
    filter_upwards [(action_memLp N U a hU hb t ht f).coeFn_toLp,
      (OPW010.permutation_preserves σ).quasiMeasurePreserving.ae_eq_comp
        (action_memLp N U a hU hb t ht f).coeFn_toLp] with X hX hp
    dsimp only [Function.comp_def] at hp
    rw [hp, hX]
    simp_rw [kernel_permute_left N U a hU t σ]

theorem action_pairing (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f g : containerSpace N U a) :
    inner ℂ (g : ContainerL2 N) ((action_memLp N U a hU hb t ht f).toLp _) =
      ∫ z, star ((g : ContainerL2 N) z.1) * Fix2.OP.containerKernel N U a t z.1 z.2 *
        (f : ContainerL2 N) z.2 ∂((ambientLaw N).prod (ambientLaw N)) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  rw [L2.inner_def]
  calc
    _ = ∫ X, star ((g : ContainerL2 N) X) *
        (∫ Y, Fix2.OP.containerKernel N U a t X Y * (f : ContainerL2 N) Y
          ∂ambientLaw N) ∂ambientLaw N := by
      apply integral_congr_ae
      filter_upwards [(action_memLp N U a hU hb t ht f).coeFn_toLp] with X hX
      simp only [hX, RCLike.inner_apply, starRingEnd_apply]
      ring
    _ = ∫ X, ∫ Y, star ((g : ContainerL2 N) X) *
        Fix2.OP.containerKernel N U a t X Y * (f : ContainerL2 N) Y
          ∂ambientLaw N ∂ambientLaw N := by
      simp_rw [← integral_const_mul, mul_assoc]
    _ = _ := (integral_prod _
      (F2OP008.containerKernel_pairing_integrable N U a hU hb t ht f g)).symm

theorem action_symmetric (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f g : containerSpace N U a) :
    inner ℂ (g : ContainerL2 N) ((action_memLp N U a hU hb t ht f).toLp _) =
      inner ℂ ((action_memLp N U a hU hb t ht g).toLp _) (f : ContainerL2 N) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  rw [← inner_conj_symm ((action_memLp N U a hU hb t ht g).toLp _) (f : ContainerL2 N),
    action_pairing N U a hU hb t ht f g, action_pairing N U a hU hb t ht g f,
    ← integral_conj]
  rw [← integral_prod_swap (fun z : Ambient N × Ambient N =>
    star ((g : ContainerL2 N) z.1) * Fix2.OP.containerKernel N U a t z.1 z.2 *
      (f : ContainerL2 N) z.2)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only [Prod.swap]
  simp only [star_mul, star_star, kernel_star, starRingEnd_apply,
    kernel_symmetry N U a hU t z.2 z.1]
  ring

end SFLean.Full.W.CC01.CDT
