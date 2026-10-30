module

public import SFLean.Full.Contrib.ACAL20.KernelIdentification
public import SFLean.W.RESID10.RepresentativeKernel

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID203

open SFLean.Full.Thermal.Energy

def sliceRepresentative (g : Geometry) (i k : ℕ) (σ : State g (i+k))
    (z : ℕ × Config k) (X : Config i) : ℂ :=
  (Real.sqrt (σ.weight z.1) : ℂ) * (σ.vector z.1).1 (Fin.append X z.2)

theorem sliceRepresentative_measurable (g : Geometry) (i k : ℕ)
    (σ : State g (i+k)) :
    StronglyMeasurable (Function.uncurry (sliceRepresentative g i k σ)) := by
  have hn : Measurable (fun p : (ℕ × Config k) × Config i => p.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun p : (ℕ × Config k) × Config i => Fin.append p.2 p.1.2) :=
    (THW008.append_measurePreserving g i k).measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hf := (THX006.stronglyMeasurable_countable_family
    (fun n => Lp.stronglyMeasurable (σ.vector n).1)).measurable
  exact (((measurable_of_countable
    (f := fun n : ℕ => (Real.sqrt (σ.weight n) : ℂ))).comp hn).mul
      (hf.comp (hn.prodMk ha))).stronglyMeasurable

theorem sliceRepresentative_coe (g : Geometry) (i k : ℕ)
    (σ : State g (i+k)) :
    ∀ᵐ z ∂Measure.count.prod (configLaw g k),
      (THX006.sliceEnsemble g i k σ z).1 =ᵐ[configLaw g i]
        sliceRepresentative g i k σ z := by
  let := THW008.configLaw_sigmaFinite g k
  rw [Measure.count, Measure.prod_sum_left, Measure.ae_sum_iff]
  intro n
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left n).ae_map_iff]
  filter_upwards [THW008.scalarSlice_coe g i k (σ.vector n).1] with Z hZ
  filter_upwards [hZ, Lp.coeFn_smul (Real.sqrt (σ.weight n) : ℂ)
    (THW008.scalarSlice g i k (σ.vector n).1 Z)] with X hX hs
  change ((Real.sqrt (σ.weight n) : ℂ) •
    THW008.scalarSlice g i k (σ.vector n).1 Z) X = _
  rw [hs]
  change (Real.sqrt (σ.weight n) : ℂ) * _ = _
  rw [hX]
  rfl

theorem sliceEnsemble_scalar_memLp {g : Geometry} {i k : ℕ}
    {σ : State g (i+k)} (hσ : spectralStateValid σ) :
    MemLp (fun z => (THX006.sliceEnsemble g i k σ z).1) 2
      (Measure.count.prod (configLaw g k)) := by
  let := THW008.configLaw_sigmaFinite g k
  apply (memLp_two_iff_integrable_sq_norm
    (continuous_fst.comp_stronglyMeasurable
      (THX006.sliceEnsemble_stronglyMeasurable g i k σ)).aestronglyMeasurable).mpr
  have heq : (fun z => ‖(THX006.sliceEnsemble g i k σ z).1‖ ^ 2) =
      fun z : ℕ × Config k => σ.weight z.1 *
        ‖THW008.scalarSlice g i k (σ.vector z.1).1 z.2‖ ^ 2 := by
    funext z
    exact THX006.sliceEnsemble_scalar_norm_sq g i k σ hσ.1 z.1 z.2
  rw [heq]
  apply THX006.integrable_count_prod
    (v := fun n Z => σ.weight n * ‖THW008.scalarSlice g i k (σ.vector n).1 Z‖ ^ 2)
  · intro n
    exact (((THW008.scalarSlice_stronglyMeasurable g i k (σ.vector n).1).norm).pow 2).const_mul _
  · intro n
    exact (THW008.scalarSlice_integrable_norm_sq g i k (σ.vector n).1).const_mul _
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hσ.1 _) (sq_nonneg _)),
      integral_const_mul, THW008.scalarSlice_integral_norm_sq,
      THW025.weight_mul_norm_sq hσ] using hσ.2.1.summable

theorem sliceRepresentative_gram {g : Geometry} {i k : ℕ}
    (σ : State g (i+k)) (hw : ∀ n, 0 ≤ σ.weight n)
    (X Y : Config i) (Z : Config k) :
    (∑' n, sliceRepresentative g i k σ (n,Z) X *
      star (sliceRepresentative g i k σ (n,Z) Y)) =
      stateKernel σ (Fin.append X Z) (Fin.append Y Z) := by
  apply tsum_congr
  intro n
  have hs : (Real.sqrt (σ.weight n) : ℂ) ^ 2 = (σ.weight n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hw n)
  dsimp only [sliceRepresentative]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = (Real.sqrt (σ.weight n) : ℂ) ^ 2 *
      (σ.vector n).1 (Fin.append X Z) * star ((σ.vector n).1 (Fin.append Y Z)) := by
        simp only [Complex.star_def]
        ring
    _ = _ := by rw [hs]; rfl

end SFLean.Full.W.RESID203
