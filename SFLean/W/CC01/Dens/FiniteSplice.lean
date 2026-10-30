module

public import SFLean.W.LTX021.KernelTools
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens

variable {I X : Type*} [Fintype I] [MeasurableSpace X]

def splice (S : Finset I) (η ω : I → X) : I → X :=
  fun i => if i ∈ S then ω i else η i

def maskedRows (μ : I → Measure X) (S : Finset I) (d : I → X) (i : I) : Measure X :=
  if i ∈ S then μ i else Measure.dirac (d i)

theorem measurable_splice (S : Finset I) :
    Measurable (fun q : (I → X) × (I → X) => splice S q.1 q.2) := by
  apply Measurable.of_eval
  intro i
  unfold splice
  split_ifs <;> fun_prop

theorem maskedRows_finite (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (S : Finset I) (d : I → X) (i : I) : IsFiniteMeasure (maskedRows μ S d i) := by
  unfold maskedRows
  split_ifs <;> infer_instance

theorem pi_splice (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (S : Finset I) (d : I → X) :
    ((Measure.pi (maskedRows μ Sᶜ d)).prod (Measure.pi (maskedRows μ S d))).map
      (fun q => splice S q.1 q.2) = Measure.pi μ := by
  letI := maskedRows_finite μ S d
  letI := maskedRows_finite μ Sᶜ d
  symm
  apply Measure.pi_eq
  intro s hs
  have hpre : (fun q : (I → X) × (I → X) => splice S q.1 q.2) ⁻¹' univ.pi s =
      (univ.pi (fun i => if i ∈ S then univ else s i)) ×ˢ
        (univ.pi (fun i => if i ∈ S then s i else univ)) := by
    ext q
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · intro h
      constructor <;> intro i <;> by_cases hi : i ∈ S
      · simp [hi]
      · simpa only [splice, if_neg hi] using h i
      · simpa only [splice, if_pos hi] using h i
      · simp [hi]
    · rintro ⟨hη,hω⟩ i
      by_cases hi : i ∈ S
      · simpa only [splice, if_pos hi] using hω i
      · simpa only [splice, if_neg hi] using hη i
  rw [Measure.map_apply (measurable_splice S) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [maskedRows, hi]

theorem pi_masked_map (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (S : Finset I) (d η : I → X) :
    (Measure.pi (maskedRows μ S d)).map (splice S η) =
      Measure.pi (maskedRows μ S η) := by
  letI := maskedRows_finite μ S d
  letI := maskedRows_finite μ S η
  have hF (i : I) : Measurable (fun x : X => if i ∈ S then x else η i) := by
    split_ifs
    · exact measurable_id
    · exact measurable_const
  change (Measure.pi (maskedRows μ S d)).map
    (fun ω i => (fun x : X => if i ∈ S then x else η i) (ω i)) = _
  rw [Measure.pi_map_pi (f := fun i x => if i ∈ S then x else η i)
    (fun i => (hF i).aemeasurable)]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [maskedRows, hi]

theorem lintegral_pi_splice (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (S : Finset I) (d : I → X) (f : (I → X) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.pi μ) =
      ∫⁻ η, ∫⁻ ω, f ω ∂Measure.pi (maskedRows μ S η)
        ∂Measure.pi (maskedRows μ Sᶜ d) := by
  letI := maskedRows_finite μ S d
  letI := maskedRows_finite μ Sᶜ d
  rw [← pi_splice μ S d, lintegral_map hf (measurable_splice S)]
  calc
    _ = ∫⁻ η, ∫⁻ ω, f (splice S η ω) ∂Measure.pi (maskedRows μ S d)
        ∂Measure.pi (maskedRows μ Sᶜ d) :=
      lintegral_prod _ (hf.comp (measurable_splice S)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro η
      have hm : Measurable (splice S η) :=
        (measurable_splice S).comp (measurable_const.prodMk measurable_id)
      rw [← pi_masked_map μ S d η]
      exact (lintegral_map hf hm).symm

end SFLean.Full.W.CC01.Dens
