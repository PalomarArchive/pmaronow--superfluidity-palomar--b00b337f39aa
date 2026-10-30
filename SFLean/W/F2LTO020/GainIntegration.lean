module

public import SFLean.Proofs.Variance.Final

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Full.W.F2LTO020
open SFLean.Variance

theorem conjugate_completion {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ Y) (he : Measurable e) (hi : Measurable e.symm) (q : Kernel Y Y) :
    ((completion q).comap e he).map e.symm =
      completion ((q.comap e he).map e.symm) := by
  ext1 x
  rw [Kernel.map_apply _ hi, Kernel.comap_apply, completion_apply,
    Measure.map_add _ _ hi, Measure.map_smul _ hi.aemeasurable,
    Measure.map_dirac' hi, e.symm_apply_apply, completion_apply,
    Kernel.map_apply _ hi, Kernel.comap_apply]
  congr 1
  simp [Measure.map_apply hi MeasurableSet.univ]

theorem subprob_of_markov_completion {X : Type} [MeasurableSpace X]
    (q : Kernel X X) [IsMarkovKernel (completion q)] : IsSubProbKernel q := by
  intro x
  calc
    q x Set.univ ≤ completion q x Set.univ := by
      rw [completion_apply, Measure.add_apply]
      exact le_self_add
    _ = 1 := measure_univ

theorem completed_gain_lower_bound {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (q : Kernel X X)
    (hq : IsSubProbKernel q) (hac : completion q ∘ₘ μ ≪ μ)
    (hchi : chiSq (completion q ∘ₘ μ) μ < ⊤)
    (O : X → ℝ) (hO : MemLp O 2 μ)
    (hinc : ∀ᵐ z ∂μ ⊗ₘ q, (1 : ℝ) ≤ O z.2 - O z.1)
    (g : ℝ) (hg : 0 ≤ g)
    (hacc : ENNReal.ofReal g ≤ ∫⁻ x, q x Set.univ ∂μ) :
    Integrable O μ ∧ Integrable O (completion q ∘ₘ μ) ∧
      g ≤ meanGain μ (completion q) O := by
  haveI : IsFiniteKernel q := (kernel_basics_final.2 μ q hq).1
  haveI : IsMarkovKernel (completion q) := def_var_completion_final q hq
  have hL : MemLp (fun x => ((completion q ∘ₘ μ).rnDeriv μ x).toReal) 2 μ :=
    (chi_square_api_final.2.2 (completion q ∘ₘ μ) μ
      ((completion q ∘ₘ μ).rnDeriv μ)
      (Measure.measurable_rnDeriv _ _)
      (Measure.withDensity_rnDeriv_eq _ _ hac).symm).2.1.mp hchi
  have hqac : q ∘ₘ μ ≪ μ := by
    rw [(kernel_basics_final.2 μ q hq).2] at hac
    exact (Measure.AbsolutelyContinuous.add_left_iff.mp hac).1
  have hi := general_gain_final μ (completion q) O hac hO hL
  have ha := completion_gain_final μ q hq hqac O hO hL
  refine ⟨hi.1, hi.2.1, ?_⟩
  rw [ha.2]
  have hm : (μ ⊗ₘ q) Set.univ = ∫⁻ x, q x Set.univ ∂μ := by
    rw [Measure.compProd_apply MeasurableSet.univ]
    rfl
  have hreal : g ≤ ((μ ⊗ₘ q) Set.univ).toReal := by
    have hh := ENNReal.toReal_mono (measure_lt_top (μ ⊗ₘ q) Set.univ).ne
      (hacc.trans_eq hm.symm)
    simpa only [ENNReal.toReal_ofReal hg] using hh
  calc
    g ≤ ((μ ⊗ₘ q) Set.univ).toReal := hreal
    _ = ∫ _z : X × X, (1 : ℝ) ∂μ ⊗ₘ q := by simp [measureReal_def]
    _ ≤ _ := integral_mono_ae (integrable_const 1) ha.1 hinc

end SFLean.Full.W.F2LTO020
