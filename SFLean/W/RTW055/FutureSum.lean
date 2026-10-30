module

public import SFLean.Full.Routes.ProbabilityNodes
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.RTW055
open SFLean.Full.Routes

def decaySum : ℝ := ∑' k : ℕ, (k:ℝ)^(-(3:ℝ)/2)

theorem summable_decay : Summable (fun k : ℕ => (k:ℝ)^(-(3:ℝ)/2)) :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem decaySum_nonneg : 0 ≤ decaySum := tsum_nonneg fun _ => by positivity

theorem sum_decay_le (u n : ℕ) :
    (∑ v ∈ Finset.Ioc u n, ((v-u:ℕ):ℝ)^(-(3:ℝ)/2)) ≤ decaySum := by
  classical
  have hinj : Set.InjOn (fun v : ℕ => v-u) (Finset.Ioc u n) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_Ioc.mp ha).1
    have hb' := (Finset.mem_Ioc.mp hb).1
    change a-u = b-u at hab
    omega
  rw [← Finset.sum_image (f := fun k : ℕ => (k:ℝ)^(-(3:ℝ)/2)) hinj]
  exact summable_decay.sum_le_tsum _ (fun _ _ => by positivity)

theorem integrable_unit_test {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : MeasurableSpace Ω) (hm : F ≤ m)
    (X : Ω → ℝ) (hX : Measurable[F] X) (hb : ∀ z, 0 ≤ X z ∧ X z ≤ 1) :
    Integrable X μ := by
  apply Integrable.of_bound ((hX.mono hm le_rfl).aestronglyMeasurable) 1
  exact Filter.Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb z).1] using (hb z).2

theorem future_sum_of_step {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (n : ℕ) (F : ℕ → MeasurableSpace Ω)
    (X Y : ℕ → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ u ≤ n, F u ≤ m)
    (hX : ∀ u ≤ n, Measurable[F u] (X u) ∧ ∀ z, 0 ≤ X u z ∧ X u z ≤ 1)
    (hY : ∀ u ≤ n, Measurable[F u] (Y u) ∧ ∀ z, 0 ≤ Y u z ∧ Y u z ≤ 1)
    (hstep : ∀ u v, u < v → v ≤ n → ∀ᵐ z ∂μ,
      condExp (F u) μ (X v) z + condExp (F u) μ (Y v) z ≤
        C*((v-u:ℕ):ℝ)^(-(3:ℝ)/2)) :
    ∀ u ≤ n, ∀ᵐ z ∂μ,
      condExp (F u) μ (fun z => ∑ v ∈ Finset.Ioc u n, X v z) z ≤ C*decaySum := by
  intro u hu
  have hXi (v : ℕ) (hv : v ≤ n) : Integrable (X v) μ :=
    integrable_unit_test μ (F v) (hF v hv) (X v) (hX v hv).1 (hX v hv).2
  have hlin := condExp_finsetSum (s := Finset.Ioc u n)
    (fun v hv => hXi v (Finset.mem_Ioc.mp hv).2) (F u)
  have hbound : ∀ᵐ z ∂μ, ∀ v ∈ Finset.Ioc u n,
      condExp (F u) μ (X v) z ≤ C*((v-u:ℕ):ℝ)^(-(3:ℝ)/2) := by
    apply (ae_all_iff).mpr
    intro v
    by_cases hv : v ∈ Finset.Ioc u n
    · have hnY : 0 ≤ᵐ[μ] condExp (F u) μ (Y v) :=
        condExp_nonneg (Filter.Eventually.of_forall fun z => (hY v (Finset.mem_Ioc.mp hv).2).2 z |>.1)
      filter_upwards [hstep u v (Finset.mem_Ioc.mp hv).1 (Finset.mem_Ioc.mp hv).2, hnY]
        with z hz hzy
      exact fun _ => le_trans (le_add_of_nonneg_right hzy) hz
    · exact Filter.Eventually.of_forall fun _ h => (hv h).elim
  filter_upwards [hlin, hbound] with z hz hb
  simp only [Finset.sum_fn, Finset.sum_apply] at hz
  rw [hz]
  calc
    _ ≤ ∑ v ∈ Finset.Ioc u n, C*((v-u:ℕ):ℝ)^(-(3:ℝ)/2) := Finset.sum_le_sum (hb)
    _ = C * ∑ v ∈ Finset.Ioc u n, ((v-u:ℕ):ℝ)^(-(3:ℝ)/2) := (Finset.mul_sum _ _ _).symm
    _ ≤ C*decaySum := mul_le_mul_of_nonneg_left (sum_decay_le u n) hC

theorem testFuture_of_decay {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : TestData Ω) (C : ℝ) (hC : 0 ≤ C)
    (hmono : ∀ u v, u ≤ v → v ≤ T.horizon → T.past u ≤ T.past v)
    (hF : ∀ u ≤ T.horizon, T.past u ≤ m)
    (hX : ∀ u ≤ T.horizon, Measurable[T.past u] (T.hard u) ∧
      ∀ z, 0 ≤ T.hard u z ∧ T.hard u z ≤ 1)
    (hY : ∀ u ≤ T.horizon, Measurable[T.past u] (T.soft u) ∧
      ∀ z, 0 ≤ T.soft u z ∧ T.soft u z ≤ 1)
    (hstep : ∀ u v, u < v → v ≤ T.horizon → ∀ᵐ z ∂μ,
      condExp (T.past u) μ (T.hard v) z + condExp (T.past u) μ (T.soft v) z ≤
        C*((v-u:ℕ):ℝ)^(-(3:ℝ)/2)) :
    testFuture μ T (C*decaySum) := by
  constructor
  · exact ⟨inferInstance, mul_nonneg hC decaySum_nonneg, hmono, hF, hX,
      future_sum_of_step μ T.horizon T.past T.hard T.soft C hC hF hX hY hstep⟩
  · refine ⟨inferInstance, mul_nonneg hC decaySum_nonneg, hmono, hF, hY, ?_⟩
    apply future_sum_of_step μ T.horizon T.past T.soft T.hard C hC hF hY hX
    intro u v huv hv
    filter_upwards [hstep u v huv hv] with z hz
    simpa only [add_comm] using hz

end SFLean.Full.W.RTW055
