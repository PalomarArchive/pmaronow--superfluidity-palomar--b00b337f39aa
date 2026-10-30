module

public import SFLean.Full.Routes.NominalNodes
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW056
open SFLean.Full.Routes

def decaySum : ℝ := ∑' k : ℕ, (k : ℝ)^(-(3:ℝ)/2)

theorem decay_summable : Summable (fun k : ℕ => (k : ℝ)^(-(3:ℝ)/2)) :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem decay_sum_nonneg : 0 ≤ decaySum :=
  tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _

theorem shifted_decay_sum_le (u n : ℕ) :
    (∑ v ∈ Finset.Ioc u n, ((v-u : ℕ) : ℝ)^(-(3:ℝ)/2)) ≤ decaySum := by
  have hinj : Set.InjOn (fun v : ℕ => v-u) (Finset.Ioc u n) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb
    change a-u = b-u at hab
    omega
  calc
    _ = ∑ k ∈ (Finset.Ioc u n).image (fun v => v-u), (k : ℝ)^(-(3:ℝ)/2) :=
      (Finset.sum_image hinj).symm
    _ ≤ decaySum := decay_summable.sum_le_tsum _
      (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)

theorem conditional_future_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hint : ∀ v ≤ n, Integrable (X v) μ)
    (hstep : ∀ u v, u < v → v ≤ n → ∀ᵐ z ∂μ,
      condExp (F u) μ (X v) z ≤ C*((v-u : ℕ) : ℝ)^(-(3:ℝ)/2)) :
    ∀ u, ∀ᵐ z ∂μ,
      condExp (F u) μ (fun z => ∑ v ∈ Finset.Ioc u n, X v z) z ≤ C*decaySum := by
  intro u
  have hlinear := condExp_finsetSum (μ := μ)
    (s := Finset.Ioc u n) (fun v hv => hint v (Finset.mem_Ioc.mp hv).2) (F u)
  have hb : ∀ᵐ z ∂μ, ∀ v ∈ Finset.Ioc u n,
      condExp (F u) μ (X v) z ≤ C*((v-u : ℕ) : ℝ)^(-(3:ℝ)/2) := by
    rw [ae_all_iff]
    intro v
    by_cases hv : v ∈ Finset.Ioc u n
    · filter_upwards [hstep u v (Finset.mem_Ioc.mp hv).1 (Finset.mem_Ioc.mp hv).2] with z hz
      exact fun _ => hz
    · exact ae_of_all _ fun _ hv' => (hv hv').elim
  filter_upwards [hlinear, hb] with z hz hbound
  have hfun : (∑ v ∈ Finset.Ioc u n, X v) =
      (fun z => ∑ v ∈ Finset.Ioc u n, X v z) := by
    ext z
    simp only [Finset.sum_apply]
  calc
    _ = ∑ v ∈ Finset.Ioc u n, condExp (F u) μ (X v) z := by
      rw [← hfun]
      simpa only [Finset.sum_apply] using hz
    _ ≤ ∑ v ∈ Finset.Ioc u n, C*((v-u : ℕ) : ℝ)^(-(3:ℝ)/2) :=
      Finset.sum_le_sum hbound
    _ = C * ∑ v ∈ Finset.Ioc u n, ((v-u : ℕ) : ℝ)^(-(3:ℝ)/2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ C*decaySum := mul_le_mul_of_nonneg_left (shifted_decay_sum_le u n) hC

end SFLean.Full.W.RTW056
