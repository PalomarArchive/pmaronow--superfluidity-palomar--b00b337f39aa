module

public import SFLean.Full.Contrib.CC01.Model.Move.Projection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move

variable {X G M Y : Type} [MeasurableSpace X] [MeasurableSpace G]
  [MeasurableSpace M] [MeasurableSpace Y]

theorem mixture_pair (μ : Measure X) [SFinite μ] (ν : Measure G)
    [IsProbabilityMeasure ν] (q : Kernel (G × X) X) [IsFiniteKernel q]
    (L : X × G → Measure M) (hL : Measurable L)
    (read : M → Y) (hread : Measurable read)
    (pair : X × X → Y) (hpair : Measurable pair)
    (he : ∀ z, (L z).map read = (q (z.2,z.1)).map (fun y => pair (z.1,y))) :
    ((μ.prod ν).bind L).map read =
      (μ.compProd (SFLean.Variance.mixture ν q)).map pair := by
  letI : IsFiniteKernel (SFLean.Variance.mixture ν q) := by
    unfold SFLean.Variance.mixture
    infer_instance
  have hq (x : X) : SFLean.Variance.mixture ν q x =
      ν.bind (fun g => q (g,x)) := by
    ext A hA
    rw [Measure.bind_apply (m := ν) (f := fun g => q (g,x)) hA (q.measurable.comp
      (measurable_id.prodMk measurable_const)).aemeasurable]
    exact SFLean.Variance.completion_glue_mixture_apply ν q x A hA
  have hfam : Measurable (fun z : (X × G) × X => pair (z.1.1,z.2)) :=
    hpair.comp (measurable_fst.fst.prodMk measurable_snd)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hread,
    Measure.lintegral_bind (m := μ.prod ν) (μ := L) (f := fun m => f (read m))
      hL.aemeasurable (hf.comp hread).aemeasurable,
    lintegral_map hf hpair,
    Measure.lintegral_compProd (μ := μ) (κ := SFLean.Variance.mixture ν q)
      (f := fun z => f (pair z)) (hf.comp hpair)]
  have hp (z : X × G) : (∫⁻ m, f (read m) ∂L z) =
      ∫⁻ y, f (pair (z.1,y)) ∂q (z.2,z.1) := by
    have hh := congrArg (fun ρ => ∫⁻ y, f y ∂ρ) (he z)
    have hpz : Measurable (fun y : X => pair (z.1,y)) :=
      hpair.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hf hread, lintegral_map hf hpz] at hh
    exact hh
  rw [lintegral_congr hp]
  have hi : Measurable (fun z : X × G => ∫⁻ y, f (pair (z.1,y)) ∂q (z.2,z.1)) :=
    (hf.comp hfam).lintegral_kernel_prod_right'
      (κ := q.comap Prod.swap measurable_swap)
  rw [lintegral_prod _ hi.aemeasurable]
  apply lintegral_congr
  intro x
  rw [hq x, Measure.lintegral_bind (m := ν) (μ := fun g => q (g,x))
    (f := fun y => f (pair (x,y)))
    (q.measurable.comp (measurable_id.prodMk measurable_const)).aemeasurable
    (hf.comp (hpair.comp (measurable_const.prodMk measurable_id))).aemeasurable]

theorem compProd_finsetAverage (μ : Measure X) [SFinite μ]
    (A : Finset ℕ) (c : ℝ≥0∞) (q : ℕ → Kernel X X) [∀ a, IsFiniteKernel (q a)]
    (K : Kernel X X) [IsFiniteKernel K] (hK : ∀ x B, K x B = c * ∑ a ∈ A, q a x B)
    (pair : X × X → Y) (hp : Measurable pair) :
    (μ.compProd K).map pair = c • ∑ a ∈ A, (μ.compProd (q a)).map pair := by
  have heq (x : X) : K x = c • ∑ a ∈ A, q a x := by
    ext B hB
    simpa only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply] using hK x B
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hp,
    Measure.lintegral_compProd (μ := μ) (κ := K) (f := fun z => f (pair z)) (hf.comp hp),
    lintegral_smul_measure, lintegral_finsetSum_measure]
  have hm (a : ℕ) : Measurable (fun x => ∫⁻ y, f (pair (x,y)) ∂q a x) :=
    (hf.comp hp).lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ x, c * ∑ a ∈ A, ∫⁻ y, f (pair (x,y)) ∂q a x ∂μ := by
      apply lintegral_congr
      intro x
      simp only [heq x, lintegral_smul_measure,
        lintegral_finsetSum_measure, smul_eq_mul]
    _ = c * ∑ a ∈ A, ∫⁻ x, ∫⁻ y, f (pair (x,y)) ∂q a x ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum A fun a _ => hm a),
        lintegral_finsetSum A (fun a _ => hm a)]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [lintegral_map hf hp,
        Measure.lintegral_compProd (μ := μ) (κ := q a) (f := fun z => f (pair z)) (hf.comp hp)]

end SFLean.Full.Contrib.CC01.Model.Move
