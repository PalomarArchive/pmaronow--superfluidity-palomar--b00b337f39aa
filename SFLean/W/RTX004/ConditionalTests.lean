module

public import SFLean.W.RTX004.Coefficients

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTX004

open SFLean.Full.Routes

theorem normalized_sum_conditional_bound {Ω I : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (F : MeasurableSpace Ω)
    (S : Finset I) (g : I → Ω → ℝ)
    (hint : ∀ i ∈ S, Integrable (g i) μ)
    (hpos : ∀ i ∈ S, ∀ z, 0 ≤ g i z)
    (N : ℕ) (hcard : S.card ≤ N) (D Q : ℝ) (hD : 1 ≤ D) (hQ : 0 ≤ Q)
    (hb : ∀ i ∈ S, ∀ᵐ z ∂μ, condExp F μ (g i) z ≤ Q) :
    ∀ᵐ z ∂μ, condExp F μ (fun y => (∑ i ∈ S, g i y)/D) z ≤ N*Q := by
  have hsum : Integrable (fun y => ∑ i ∈ S, g i y) μ := integrable_finsetSum S hint
  have hmono := condExp_mono (m := F) (hsum.div_const D) hsum
    (.of_forall fun y => div_le_self (Finset.sum_nonneg fun i hi => hpos i hi y) hD)
  have hlinear : ∀ᵐ z ∂μ, condExp F μ (fun y => ∑ i ∈ S, g i y) z =
      ∑ i ∈ S, condExp F μ (g i) z := by
    have he : (fun y => ∑ i ∈ S, g i y) = ∑ i ∈ S, g i := by
      funext y
      simp only [Finset.sum_apply]
    rw [he]
    filter_upwards [condExp_finsetSum hint F] with z hz
    simpa only [Finset.sum_apply] using hz
  have hall : ∀ᵐ z ∂μ, ∀ i ∈ S, condExp F μ (g i) z ≤ Q :=
    (Filter.eventually_all_finite S.finite_toSet).mpr hb
  filter_upwards [hmono, hlinear, hall] with z hz he hbound
  apply hz.trans
  rw [he]
  calc
    _ ≤ ∑ _i ∈ S, Q := Finset.sum_le_sum hbound
    _ = (S.card : ℝ)*Q := by simp
    _ ≤ N*Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hQ

theorem area_test_conditional_bound (H R Rc : ℕ) (x : Vertex)
    (u v : ℕ) (huv : u < v) (hv : v ≤ (H/64)/2)
    (f : List Vertex → Vertex → ℝ) (B M D : ℝ) (hM : 0 ≤ M) (hD : 1 ≤ D)
    (hpos : ∀ ω : AreaSeed H, ∀ y, 0 ≤ f (polygon H x ω) y)
    (hbound : ∀ ω : AreaSeed H, ∀ y, f (polygon H x ω) y ≤ B)
    (hmass : ∀ ω : AreaSeed H, ∀ t : ℤ,
      Summable (fun w : Fin 2 → ℤ => f (polygon H x ω) (ofInt ![t,w 0,w 1])) ∧
      (∑' w : Fin 2 → ℤ, f (polygon H x ω) (ofInt ![t,w 0,w 1])) ≤ M) :
    ∀ᵐ z ∂(areaLaw H).prod (areaLaw H),
      condExp ((areaTests H R Rc x).past u) ((areaLaw H).prod (areaLaw H))
        (fun y => (∑ b : Fin 4, ∑ s ∈ ({v,H/64-v} : Finset ℕ),
          f (polygon H x y.2) (translate (areaRoot H x y.1) (areaBase H y.1 b s)))/D) z ≤
      8*(((1024/cvel^2)*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2))*M) := by
  let : IsProbabilityMeasure (areaLaw H) := SFLean.Full.W.RTW054.areaLaw_probability H
  let S : Finset (Fin 4 × ℕ) := Finset.univ ×ˢ {v,H/64-v}
  let g : (Fin 4 × ℕ) → (AreaSeed H × AreaSeed H) → ℝ := fun i z =>
    f (polygon H x z.2) (translate (areaRoot H x z.1) (areaBase H z.1 i.1 i.2))
  have hint (i : Fin 4 × ℕ) : Integrable (g i) ((areaLaw H).prod (areaLaw H)) := by
    apply (integrable_const B).mono' (sample_test_measurable H x i.1 i.2 f).aestronglyMeasurable
    exact .of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos z.2 _)]
      exact hbound z.2 _
  have hb (i : Fin 4 × ℕ) (hi : i ∈ S) :
      ∀ᵐ z ∂(areaLaw H).prod (areaLaw H),
        condExp ((areaTests H R Rc x).past u) ((areaLaw H).prod (areaLaw H)) (g i) z ≤
          ((1024/cvel^2)*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2))*M := by
    have hs : i.2 ∈ ({v,H/64-v} : Finset ℕ) := (Finset.mem_product.mp hi).2
    have he : g i = fun z => f (polygon H x z.2)
        (testCell H i.1 i.2 (areaRoot H x z.1)
          (fun j => ⌊position (z.1.2 i.1) j v / 8⌋)) := by
      funext z
      change f (polygon H x z.2)
        (translate (areaRoot H x z.1) (areaBase H z.1 i.1 i.2)) = _
      rw [sample_eq_testCell H x v i.2 hv hs i.1 z]
    rw [he]
    exact SFLean.Full.W.RTW054.area_conditional_weighted_test H R Rc x u v huv i.1
      (fun w z => f (polygon H x z.2) (testCell H i.1 i.2 (areaRoot H x z.1) w))
      (fun w => coefficient_measurable H R Rc x u i.1 i.2 w f)
      (fun _ z => hpos z.2 _) M
      (fun z => testCell_summation H i.1 i.2 (areaRoot H x z.1) _ M (hmass z.2))
  have hcard : S.card ≤ 8 := by
    have ht : ({v,H/64-v} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    simpa [S, Finset.card_product] using Nat.mul_le_mul_left 4 ht
  have h := normalized_sum_conditional_bound ((areaTests H R Rc x).past u) S g
    (fun i _ => hint i) (fun _ _ z => hpos z.2 _) 8 hcard D _ hD
    (by positivity) hb
  simpa only [S, g, Finset.sum_product, Nat.cast_ofNat] using h

end SFLean.Full.W.RTX004
